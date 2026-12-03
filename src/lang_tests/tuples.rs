use crate::passes::Passes;

/// The signature and the text of the def `name` of `p`.
fn def(p: &Passes, name: &str) -> String {
    format!("{} {}", p.signature(name).unwrap(), p.def_body(&format!("program.{name}")).unwrap().text())
}

#[test]
fn tuples_print_back_as_written() {
    let spec = "(def (mk n t:term) (n + 1, (t | (lowbits lowbits_lims) | unshift), n)) (def (swap t:(num, num)) (a, b) = t | (b, a)) (def (f g) g | u = (swap (2, 3)) | (a, b) = u | (if (a > b) ((c, d, e) = (mk a) | d) id)) prepass=f";
    let p = Passes::parse(spec).unwrap();
    assert_eq!(
        [def(&p, "mk"), def(&p, "swap"), def(&p, "f")],
        [
            "(mk n:num t:term) (num, term, num) (n + 1, (t | (lowbits lowbits_lims) | unshift), n)",
            "(swap t:(num, num)) (num, num) (a, b) = t | (b, a)",
            "(f g:term) term u = (swap (2, 3)) | (a, b) = u | (if (a > b) ((c, d, e) = (mk a) | d) id)",
        ]
    );
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "tuples are written back as read");
}

#[test]
fn steps_that_pass_a_tuple_on_print_back_as_written() {
    let spec = "(def (mk n) (n + 1, n)) (def (swap t:(num, num)) (a, b) = t | (b, a)) (def (f a) (mk a) | (print \"made\" a) | k = a * 2 | swap | (print k)) (def (h) (y, z) = ((mk 1) | (print 1)) | x = y + z | (u, w) = ((2, 3) | (print x)) | (print u w)) prepass=all_of | h";
    let p = Passes::parse(spec).unwrap();
    assert_eq!(
        [def(&p, "f"), def(&p, "h")],
        [
            "(f a:num) (num, num) (mk a) | (print \"made\" a) | k = a * 2 | swap | (print k)",
            "(h) (y, z) = ((mk 1) | (print 1)) | x = y + z | (u, w) = ((2, 3) | (print x)) | (print u w)",
        ]
    );
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "the joints are written back as read");
}
