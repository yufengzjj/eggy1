use crate::lang::defs::{show_def, sig_of};
use crate::passes::Passes;

#[test]
fn tuples_print_back_as_written() {
    crate::lang_tests::mba_names();
    let spec = "(def (mk n t:term) (n + 1, (t | (lowbits lowbits_lims) | unshift), n)) (def (swap t:(num, num)) (a, b) = t | (b, a)) (def (f g) g | u = (swap (2, 3)) | (a, b) = u | (if (a > b) ((c, d, e) = (mk a) | d) id)) prepass=f";
    let p = Passes::parse(spec).unwrap();
    let shown: Vec<String> = p.defs[p.defs.len() - 3..].iter().map(|d| format!("{} {}", sig_of(d), show_def(d))).collect();
    assert_eq!(
        shown,
        [
            "(mk n:num t:term) (num, term, num) (def (mk n:num t:term) (n + 1, (t | (lowbits lowbits_lims) | unshift), n))",
            "(swap t:(num, num)) (num, num) (def (swap t:(num, num)) (a, b) = t | (b, a))",
            "(f g:term) term (def (f g:term) g | u = (swap (2, 3)) | (a, b) = u | (if (a > b) ((c, d, e) = (mk a) | d) id))",
        ]
    );
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "tuples are written back as read");
}

#[test]
fn steps_that_pass_a_tuple_on_print_back_as_written() {
    crate::lang_tests::mba_names();
    let spec = "(def (mk n) (n + 1, n)) (def (swap t:(num, num)) (a, b) = t | (b, a)) (def (f a) (mk a) | (print \"made\" a) | k = a * 2 | swap | (print k)) (def (h) (y, z) = ((mk 1) | (print 1)) | x = y + z | (u, w) = ((2, 3) | (print x)) | (print u w)) prepass=all_of | h";
    let p = Passes::parse(spec).unwrap();
    let shown: Vec<String> = p.defs[p.defs.len() - 2..].iter().map(|d| show_def(d)).collect();
    assert_eq!(shown, ["(def (f a:num) (mk a) | (print \"made\" a) | k = a * 2 | swap | (print k))", "(def (h) (y, z) = ((mk 1) | (print 1)) | x = y + z | (u, w) = ((2, 3) | (print x)) | (print u w))"]);
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "the joints are written back as read");
}
