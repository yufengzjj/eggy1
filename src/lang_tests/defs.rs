use crate::passes::Passes;

#[test]
fn a_def_call_is_an_application() {
    let p = Passes::parse("(def (f n:num) n + 1) (def (g p:[term]->[term] x) x | p | rewrite) prepass=(if (f 2) (g (tfunc tfunc_lims)) id)").unwrap();
    let body = p.def_body("mba.prepass_steps").unwrap();
    let args = body.call_of("pipe.if").unwrap_or_else(|| panic!("{}", body.text()));
    assert_eq!([args[0].text(), args[1].text()], ["(f 2)", "(g (tfunc tfunc_lims))"]);
    assert_eq!(body.text(), "(if (f 2) (g (tfunc tfunc_lims)) id)");
}

#[test]
fn inline_calls_print_as_written() {
    let p = Passes::parse("(def @inline (k n p:[term]->[term]) (if (n > 1) p id)) (def @inline (two r:[term] p:[term]->[term]) p | (union id r)) prepass=(r = all_of) | (filter (size < (on_main 0 size r))) | (k 2 rewrite) | (k time_limit rewrite) | (two r rewrite) | (two r (r = all_of))").unwrap();
    assert_eq!(p.def_body("mba.prepass_steps").unwrap().text(), "r = all_of | (filter (size < (on_main 0 size r))) | (k 2 rewrite) | (k time_limit rewrite) | (two r rewrite) | (two r (r = all_of))", "printed as written");
}

#[test]
fn a_definition_read_alone_takes_what_its_steps_take() {
    let p = Passes::parse("(def (f k:num t) t | (if (size <= k) (lowbits lowbits_lims) id))").unwrap();
    assert_eq!(p.signature("f").as_deref(), Some("(f k:num t:term) term"), "the condition reads an element, which the last parameter is");
}
