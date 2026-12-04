//! Module for converting infix arithmetic expressions to prefix notation.
//! Supports operators: +, -, *, / and parentheses.
//! Variables consist of letters, numbers consist of digits.

use crate::expr_convert::Token::RParen;

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Num(u64),
    Operand(String),
    Operator(String),
    LParen,
    RParen,
    Comma,
}

/// Tokenize an infix expression string into a vector of Tokens.
/// Assumes valid characters: letters (variables), digits (numbers), operators, parentheses.
fn tokenize(expr: &str) -> Vec<Token> {
    let mut tokens = Vec::new();
    let mut chars = expr.chars().peekable();

    while let Some(&c) = chars.peek() {
        match c {
            ' ' | '"' => {
                chars.next();
            }
            '(' => {
                tokens.push(Token::LParen);
                chars.next();
            }
            ')' => {
                tokens.push(RParen);
                chars.next();
            }
            ',' => {
                tokens.push(Token::Comma);
                chars.next();
            }
            '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^' | '~' => {
                tokens.push(Token::Operator(c.to_string()));
                chars.next();
            }
            '<' => {
                chars.next();
                if let Some(&'<') = chars.peek() {
                    chars.next();
                    tokens.push(Token::Operator("<<".to_string()));
                } else {
                    break;
                }
            }
            '>' => {
                chars.next();
                if let Some(&'>') = chars.peek() {
                    chars.next();
                    tokens.push(Token::Operator(">>".to_string()));
                } else {
                    break;
                }
            }
            _ if c == '_' || c.is_ascii_alphabetic() => {
                let mut ident = String::new();
                while let Some(&ch) = chars.peek() {
                    if ch == '_' || ch.is_ascii_alphanumeric() {
                        ident.push(ch);
                        chars.next();
                    } else {
                        break;
                    }
                }
                let sym_op = egg2sym_op(&ident);
                if sym_op == "_" {
                    tokens.push(Token::Operand(ident));
                } else {
                    tokens.push(Token::Operator(sym_op.to_string()));
                }
            }
            _ if c.is_ascii_digit() => {
                let mut num = String::new();
                let mut count = 0;
                let mut first = '_';
                while let Some(&ch) = chars.peek() {
                    if (count == 1 && first == '0' && ch == 'x')
                        || ch.is_ascii_digit()
                        || (num.starts_with("0x") && ch.is_ascii_hexdigit())
                    {
                        num.push(ch);
                        if count == 0 {
                            first = ch;
                        }
                        chars.next();
                    } else {
                        break;
                    }
                    count += 1;
                }
                // Literals wrap modulo 2^64, which every numeric type truncates further.
                let (digits, radix) = match num.strip_prefix("0x") {
                    Some(h) => (h, 16),
                    None => (num.as_str(), 10),
                };
                let v = digits.chars().fold(0u64, |v, c| v.wrapping_mul(radix).wrapping_add(c.to_digit(radix as u32).unwrap() as u64));
                tokens.push(Token::Num(v));
            }
            _ => {
                chars.next();
            }
        }
    }
    tokens
}

#[derive(Debug, Clone)]
enum Ast {
    Num(u64),
    Operand(String),
    BinaryOp(String, Box<Ast>, Box<Ast>),
    UnaryOp(String, Box<Ast>),
}

/// Returns precedence of operator: higher number = higher precedence.
fn precedence(op: &str) -> u8 {
    match op {
        "*" | "/" | "%" => 5,
        "+" | "-" => 4,
        "<<" | ">>" => 3,
        "&" => 2,
        "^" => 1,
        "|" => 0,
        _ => 0, // unknown operator (including single '<' and '>')
    }
}

/// Whether operator is left‑associative (all our operators are).
fn is_left_associative(_op: &str) -> bool {
    true
}

/// Parse tokens using a recursive descent Pratt parser.
/// Returns (parsed AST, remaining tokens).
fn parse_infix_expr(tokens: &[Token], min_prec: u8) -> Result<(Ast, &[Token]), String> {
    let (mut left, mut rest) = parse_atom(tokens)?;

    while let Some(&Token::Operator(ref op)) = rest.first() {
        let prec = precedence(op);
        if prec < min_prec {
            break;
        }
        let next_min_prec = if is_left_associative(op) {
            prec + 1
        } else {
            prec
        };
        rest = &rest[1..];
        let (right, remaining) = parse_infix_expr(rest, next_min_prec)?;
        left = Ast::BinaryOp(op.clone(), Box::new(left), Box::new(right));
        rest = remaining;
    }
    Ok((left, rest))
}

fn is_unary_op(op: &str) -> bool {
    matches!(op, "-" | "~" | "Num")
}

fn parse_atom(tokens: &[Token]) -> Result<(Ast, &[Token]), String> {
    match tokens.first() {
        Some(Token::Num(num)) => Ok((Ast::Num(*num), &tokens[1..])),
        Some(Token::Operand(s)) if matches!(tokens.get(1), Some(Token::LParen)) => {
            if s != "mulhi" {
                return Err(format!("unknown function {s}; the only one is mulhi(a, b)"));
            }
            let (a, r1) = parse_infix_expr(&tokens[2..], 0)?;
            let r2 = match r1.first() {
                Some(Token::Comma) => &r1[1..],
                t => return Err(format!("expected ',' in call to {s}, found {}", token_text(t))),
            };
            let (b, r3) = parse_infix_expr(r2, 0)?;
            let r4 = match r3.first() {
                Some(RParen) => &r3[1..],
                t => return Err(format!("expected ')' in call to {s}, found {}", token_text(t))),
            };
            Ok((Ast::BinaryOp(s.clone(), Box::new(a), Box::new(b)), r4))
        }
        Some(Token::Operand(s)) => Ok((Ast::Operand(s.clone()), &tokens[1..])),
        Some(Token::LParen) => {
            let (expr, rest) = parse_infix_expr(&tokens[1..], 0)?;
            match rest.first() {
                Some(RParen) => Ok((expr, &rest[1..])),
                t => Err(format!("expected ')', found {}", token_text(t))),
            }
        }
        Some(Token::Operator(c)) if is_unary_op(c) => {
            let (operand, rest) = parse_atom(&tokens[1..])?;
            Ok((Ast::UnaryOp(c.clone(), Box::new(operand)), rest))
        }
        t => Err(format!("expected an operand, found {}", token_text(t))),
    }
}

fn token_text(t: Option<&Token>) -> String {
    match t {
        None => "the end of the expression".into(),
        Some(Token::Num(n)) => format!("{n}"),
        Some(Token::Operand(s)) | Some(Token::Operator(s)) => format!("'{s}'"),
        Some(Token::LParen) => "'('".into(),
        Some(RParen) => "')'".into(),
        Some(Token::Comma) => "','".into(),
    }
}

/// The egglog term of an infix expression, or why it is not one.
pub fn parse_infix(expr: &str) -> Result<String, String> {
    if let Some(c) = expr.chars().find(|c| !(c.is_ascii_alphanumeric() || " _()+-*/%&|^~,<>".contains(*c))) {
        return Err(format!("unexpected character '{c}'"));
    }
    if expr.replace("<<", "").replace(">>", "").contains(['<', '>']) {
        return Err("'<' and '>' are only read as '<<' and '>>'".into());
    }
    let tokens = tokenize(expr);
    let (ast, rest) = parse_infix_expr(&tokens, 0)?;
    if let Some(t) = rest.first() {
        return Err(format!("unexpected {} after the expression", token_text(Some(t))));
    }
    Ok(prefix_to_egglog(&ast_to_prefix(&ast), true))
}

pub fn infix_to_prefix(expr: &str) -> String {
    let tokens = tokenize(expr);
    let (ast, rest) = parse_infix_expr(&tokens, 0).unwrap_or_else(|e| panic!("{e}: {expr}"));
    assert!(rest.is_empty(), "Unconsumed tokens: {:?}", rest);
    ast_to_prefix(&ast)
}
pub fn prefix_to_infix(expr: &str) -> String {
    let tokens = tokenize(expr);
    let (ast, rest) = parse_prefix_expr(&tokens, 0);
    assert!(rest.is_empty(), "Unconsumed tokens: {:?}", rest);
    ast_to_infix(&ast)
}

pub fn prefix_to_egglog(expr: &str, is_expr: bool) -> String {
    let tokens = tokenize(expr);
    let (ast, rest) = parse_prefix_expr(&tokens, 0);
    assert!(rest.is_empty(), "Unconsumed tokens: {:?}", rest);
    ast_to_egglog(&ast, is_expr)
}

pub fn infix_to_egglog(expr: &str, is_expr: bool) -> String {
    let expr = infix_to_prefix(expr);
    prefix_to_egglog(&expr, is_expr)
}
pub fn egglog_to_infix(expr: &str, norm: &impl Fn(i64) -> i64) -> String {
    let tokens = tokenize(expr);
    let (ast, rest) = parse_prefix_expr(&tokens, 0);
    assert!(rest.is_empty(), "Unconsumed tokens: {:?}", rest);
    let ast = normalize_nums(ast, norm);
    ast_to_infix(&tidy_signs(ast, norm))
}

/// `a + -k` as `a - k`, `a - -k` as `a + k` and `a ± (-k * x)` as `a ∓ (k * x)`, for constants
/// that print negative and whose negation does not; constant factors go first.
fn tidy_signs(ast: Ast, norm: &impl Fn(i64) -> i64) -> Ast {
    let flip = |a: &Ast| match a {
        Ast::Num(n) if (*n as i64) < 0 && norm((*n as i64).wrapping_neg()) > 0 => {
            Some(Ast::Num(norm((*n as i64).wrapping_neg()) as u64))
        }
        _ => None,
    };
    let flip_term = |a: &Ast| match a {
        Ast::BinaryOp(op, l, r) if op == "*" => match (flip(l), flip(r)) {
            (Some(k), _) => Some(Ast::BinaryOp(op.clone(), Box::new(k), r.clone())),
            (None, Some(k)) => Some(Ast::BinaryOp(op.clone(), l.clone(), Box::new(k))),
            _ => None,
        },
        a => flip(a),
    };
    match ast {
        Ast::BinaryOp(op, l, r) => {
            let (l, r) = (tidy_signs(*l, norm), tidy_signs(*r, norm));
            match op.as_str() {
                "+" => {
                    if let Some(k) = flip_term(&r) {
                        return Ast::BinaryOp("-".into(), Box::new(l), Box::new(k));
                    }
                    if !matches!(r, Ast::Num(_))
                        && let Some(k) = flip_term(&l)
                    {
                        return Ast::BinaryOp("-".into(), Box::new(r), Box::new(k));
                    }
                }
                "-" => {
                    if let Some(k) = flip_term(&r) {
                        return Ast::BinaryOp("+".into(), Box::new(l), Box::new(k));
                    }
                }
                "*" if matches!(r, Ast::Num(_)) && !matches!(l, Ast::Num(_)) => {
                    return Ast::BinaryOp(op, Box::new(r), Box::new(l));
                }
                _ => {}
            }
            Ast::BinaryOp(op, Box::new(l), Box::new(r))
        }
        Ast::UnaryOp(op, a) if op == "Num" => tidy_signs(*a, norm),
        Ast::UnaryOp(op, a) => Ast::UnaryOp(op, Box::new(tidy_signs(*a, norm))),
        a => a,
    }
}

/// Fold each constant through `norm` (truncation to the active numeric width)
/// so extraction ties between width-equivalent twins (e.g. 0x100 vs 0 in i8)
/// always display in canonical form. `-(Num n)` is folded as a unit to avoid
/// double negation artifacts like `--0x80`.
fn normalize_nums(ast: Ast, norm: &impl Fn(i64) -> i64) -> Ast {
    match ast {
        Ast::Num(n) => Ast::Num(norm(n as i64) as u64),
        Ast::UnaryOp(op, inner) => {
            if op == "-" {
                if let Ast::Num(n) = *inner {
                    return Ast::Num(norm((n as i64).wrapping_neg()) as u64);
                }
            }
            Ast::UnaryOp(op, Box::new(normalize_nums(*inner, norm)))
        }
        Ast::BinaryOp(op, l, r) => Ast::BinaryOp(
            op,
            Box::new(normalize_nums(*l, norm)),
            Box::new(normalize_nums(*r, norm)),
        ),
        other => other,
    }
}

fn ast_to_prefix(ast: &Ast) -> String {
    match ast {
        Ast::Num(s) => s.to_string(),
        Ast::Operand(s) => s.clone(),
        Ast::UnaryOp(op, operand) => {
            format!("({} {})", op, ast_to_prefix(operand))
        }
        Ast::BinaryOp(op, left, right) => {
            format!("({} {} {})", op, ast_to_prefix(left), ast_to_prefix(right))
        }
    }
}

fn egg2sym_op(op: &str) -> &'static str {
    match op {
        "Add" => "+",
        "Sub" => "-",
        "Mul" => "*",
        "Div" => "/",
        "Mod" => "%",
        "And" => "&",
        "Or" => "|",
        "Xor" => "^",
        "Shl" => "<<",
        "Shr" => ">>",
        "Neg" => "-",
        "Not" => "~",
        "Num" => "Num",
        _ => "_",
    }
}

fn parse_prefix_op(tokens: &[Token]) -> (Ast, &[Token]) {
    match tokens.first() {
        Some(Token::Operator(op)) => {
            let (left, rest1) = parse_prefix_expr(&tokens[1..], 0);
            match rest1.first() {
                None => {
                    panic!("Mismatched operand for operator:{}", op);
                }
                Some(v) => match v {
                    RParen => (Ast::UnaryOp(op.clone(), Box::new(left)), rest1),
                    _ => {
                        let (right, rest2) = parse_prefix_expr(rest1, 0);
                        (
                            Ast::BinaryOp(op.clone(), Box::new(left), Box::new(right)),
                            rest2,
                        )
                    }
                },
            }
        }
        Some(Token::Operand(op)) => match op.as_str() {
            "Num" | "Var" => parse_prefix_expr(&tokens[1..], 0),
            "Mulhi" | "mulhi" => {
                let (l, r1) = parse_prefix_expr(&tokens[1..], 0);
                let (r, r2) = parse_prefix_expr(r1, 0);
                (
                    Ast::BinaryOp("mulhi".to_string(), Box::new(l), Box::new(r)),
                    r2,
                )
            }
            _ => panic!("Unexpected operand {}", op),
        },
        _ => panic!("Expected binary operator, found {:?}", tokens.first()),
    }
}

fn parse_prefix_expr(tokens: &[Token], _min_prec: u8) -> (Ast, &[Token]) {
    match tokens.first() {
        Some(Token::Num(num)) => (Ast::Num(*num), &tokens[1..]),
        Some(Token::Operand(s)) => (Ast::Operand(s.clone()), &tokens[1..]),
        Some(Token::LParen) => {
            let (ast, rest) = parse_prefix_op(&tokens[1..]);
            if let Some(RParen) = rest.first() {
                (ast, &rest[1..])
            } else {
                panic!("Mismatched parentheses");
            }
        }
        Some(Token::Operator(op)) if is_unary_op(op) => {
            let (operand, rest) = parse_prefix_expr(&tokens[1..], 0);
            (Ast::UnaryOp(op.clone(), Box::new(operand)), rest)
        }
        _ => panic!(
            "Unexpected token in prefix expression: {:?}",
            tokens.first()
        ),
    }
}

fn ast_to_infix(ast: &Ast) -> String {
    match ast {
        Ast::Num(s) => {
            let n = *s as i64;
            if n > 9 {
                format!("{:#x}", n)
            } else if n < -9 {
                format!("-{:#x}", -(n as i128))
            } else {
                n.to_string()
            }
        }
        Ast::Operand(s) => s.clone(),
        Ast::UnaryOp(op, operand) => {
            let operand_str = ast_to_infix(operand);
            format!("{}{}", if op == "Num" { "" } else { op }, operand_str)
        }
        Ast::BinaryOp(op, left, right) if op == "mulhi" => {
            format!("mulhi({}, {})", ast_to_infix(left), ast_to_infix(right))
        }
        Ast::BinaryOp(op, left, right) => {
            let left_str = ast_to_infix(left);
            let right_str = ast_to_infix(right);
            let expr = format!("{} {} {}", left_str, op, right_str);
            format!("({})", expr)
        }
    }
}

fn ast_to_egglog(ast: &Ast, is_expr: bool) -> String {
    match ast {
        Ast::Num(s) => {
            format!("(Num {})", *s as i64)
        }
        Ast::Operand(s) => {
            if is_expr {
                format!("(Var \"{}\")", s)
            } else {
                s.clone()
            }
        }
        Ast::UnaryOp(op, operand) => {
            let operand_str = ast_to_egglog(operand, is_expr);
            match op.as_str() {
                "-" => {
                    if let Ast::Num(v) = operand.as_ref() {
                        format!("(Num {})", (*v as i64).wrapping_neg())
                    } else {
                        format!("(Neg {})", operand_str)
                    }
                }
                "~" => {
                    format!("(Not {})", operand_str)
                }
                "Num" => {
                    format!("(Num {})", operand_str)
                }
                _ => panic!("Unexpected unary operator {}", op),
            }
        }
        Ast::BinaryOp(op, left, right) => {
            let left_str = ast_to_egglog(left, is_expr);
            let right_str = ast_to_egglog(right, is_expr);
            match op.as_str() {
                "mulhi" => {
                    format!("(Mulhi {} {})", left_str, right_str)
                }
                "+" => {
                    format!("(Add {} {})", left_str, right_str)
                }
                "-" => {
                    format!("(Sub {} {})", left_str, right_str)
                }
                "*" => {
                    format!("(Mul {} {})", left_str, right_str)
                }
                "/" => {
                    format!("(Div {} {})", left_str, right_str)
                }
                "%" => {
                    format!("(Mod {} {})", left_str, right_str)
                }
                "&" => {
                    format!("(And {} {})", left_str, right_str)
                }
                "|" => {
                    format!("(Or {} {})", left_str, right_str)
                }
                "^" => {
                    format!("(Xor {} {})", left_str, right_str)
                }
                "<<" => {
                    format!("(Shl {} {})", left_str, right_str)
                }
                ">>" => {
                    format!("(Shr {} {})", left_str, right_str)
                }
                _ => panic!("Unexpected binary operator {}", op),
            }
        }
    }
}

/// Whether `s` is an egglog term (`(Add (Var "x") (Num 1))`) rather than an infix expression.
pub fn is_egglog(s: &str) -> bool {
    const HEADS: [&str; 15] = ["Num", "Var", "Add", "Sub", "Mul", "Div", "Mod", "And", "Or", "Xor", "Shr", "Shl", "Mulhi", "Not", "Neg"];
    let Some(rest) = s.trim_start().strip_prefix('(') else { return false };
    let head: String = rest.chars().take_while(char::is_ascii_alphanumeric).collect();
    let after = rest[head.len()..].trim_start();
    HEADS.contains(&head.as_str()) && after.starts_with(|c: char| c == '(' || c == '"' || c == '-' || c.is_ascii_digit())
}

#[cfg(test)]
mod tests {
    use super::prefix_to_infix;

    #[test]
    fn prefix_to_infix_forms() {
        for (prefix, infix) in [
            ("(+ a b)", "(a + b)"),
            ("(- a b)", "(a - b)"),
            ("(* a b)", "(a * b)"),
            ("(/ a b)", "(a / b)"),
            ("(% a b)", "(a % b)"),
            ("(& a b)", "(a & b)"),
            ("(| a b)", "(a | b)"),
            ("(^ a b)", "(a ^ b)"),
            ("(<< a b)", "(a << b)"),
            ("(>> a b)", "(a >> b)"),
            ("(+ (+ a b) c)", "((a + b) + c)"),
            ("(+ a (* b c))", "(a + (b * c))"),
            ("(* (* a b) c)", "((a * b) * c)"),
            ("(* (+ a b) (- c d))", "((a + b) * (c - d))"),
            ("(| (& a b) c)", "((a & b) | c)"),
            ("(^ a (& b c))", "(a ^ (b & c))"),
            ("(& a (% b c))", "(a & (b % c))"),
            ("(/ (* (+ a b) (- c d)) e)", "(((a + b) * (c - d)) / e)"),
            ("(+ a (* b (- c (/ d (+ e f)))))", "(a + (b * (c - (d / (e + f)))))"),
            ("(| (& a b) (% (* (+ c d) (^ e f)) g))", "((a & b) | (((c + d) * (e ^ f)) % g))"),
            ("-a", "-a"),
            ("~a", "~a"),
            ("-(+ a b)", "-(a + b)"),
            ("~(& a b)", "~(a & b)"),
            ("(+ -a b)", "(-a + b)"),
            ("(& a ~b)", "(a & ~b)"),
            ("(+ -(& a b) ~(* c d))", "(-(a & b) + ~(c * d))"),
            ("(+ ~-a -~b)", "(~-a + -~b)"),
        ] {
            assert_eq!(prefix_to_infix(prefix), infix, "{prefix}");
        }
    }
}
