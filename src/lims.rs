//! The foreign types of the library that hold the limits of the passes: one type per family of
//! passes, made by its built-in `new_NAME` from numbers, nested where a family reads the limits
//! of another (`tfunc_lims` holds a `proof_lims`). A pass takes the value of its family as a
//! parameter. The key, a hash of the fields made once, tells values apart and keys the memos of
//! the passes that read them.

use crate::lang::Value;
use crate::lang::builtins::Impl;
use crate::lang::eval::Env;
use crate::lang::types::{Sig, Ty};
use crate::lang::value::{Foreign, Obj};
use std::cell::RefCell;
use std::hash::{Hash, Hasher};

/// A field of a limits type: a number (`inf` is the type's largest value) or a nested one,
/// whose key is the hash of its fields, made once.
pub(crate) trait Field: Copy {
    fn read(v: &Value) -> Self;
    fn key(&self) -> u64;
    fn same(&self, o: &Self) -> bool {
        self.key() == o.key()
    }
    fn show(&self) -> String;
}

fn num(v: &Value) -> u64 {
    match v {
        Value::Num(n) => *n,
        _ => unreachable!("a limit is a number"),
    }
}

fn shown(n: u64, max: u64) -> String {
    if n == max { "inf".into() } else { n.to_string() }
}

impl Field for usize {
    fn read(v: &Value) -> usize {
        num(v) as usize
    }
    fn key(&self) -> u64 {
        *self as u64
    }
    fn show(&self) -> String {
        shown(*self as u64, usize::MAX as u64)
    }
}

impl Field for u32 {
    fn read(v: &Value) -> u32 {
        num(v).min(u32::MAX as u64) as u32
    }
    fn key(&self) -> u64 {
        *self as u64
    }
    fn show(&self) -> String {
        shown(*self as u64, u32::MAX as u64)
    }
}

impl Field for u64 {
    fn read(v: &Value) -> u64 {
        num(v)
    }
    fn key(&self) -> u64 {
        *self
    }
    fn show(&self) -> String {
        shown(*self, u64::MAX)
    }
}

/// The value of the foreign type `T` that `v` holds.
pub(crate) fn of<T: Foreign + Copy>(v: &Value) -> Option<T> {
    match v {
        Value::Foreign(o) => o.get::<T>().copied(),
        _ => None,
    }
}

macro_rules! lims {
    ($($(#[doc = $doc:literal])* $ty:ident $name:literal { $($field:ident: $ft:ty),* $(,)? })*) => {
        $(
            $(#[doc = $doc])*
            #[derive(Clone, Copy, Debug)]
            pub(crate) struct $ty {
                $(pub(crate) $field: $ft,)*
                key: u64,
            }

            impl $ty {
                #[allow(clippy::too_many_arguments)]
                fn new($($field: $ft),*) -> $ty {
                    let mut h = std::collections::hash_map::DefaultHasher::new();
                    $name.hash(&mut h);
                    $(Field::key(&$field).hash(&mut h);)*
                    $ty { $($field,)* key: h.finish() }
                }
            }

            impl Field for $ty {
                fn read(v: &Value) -> $ty {
                    of::<$ty>(v).expect(concat!("a value of type ", $name))
                }
                fn key(&self) -> u64 {
                    self.key
                }
                fn show(&self) -> String {
                    Foreign::show(self)
                }
            }

            impl PartialEq for $ty {
                fn eq(&self, o: &$ty) -> bool {
                    self.key == o.key
                }
            }

            impl Eq for $ty {}

            impl Hash for $ty {
                fn hash<H: Hasher>(&self, h: &mut H) {
                    self.key.hash(h);
                }
            }

            impl Foreign for $ty {
                const NAME: &'static str = $name;

                fn same(&self, o: &$ty) -> bool {
                    self.key == o.key
                }

                fn show(&self) -> String {
                    let fields: Vec<String> = vec![$(Field::show(&self.$field)),*];
                    format!("{}({})", $name, fields.join(", "))
                }
            }
        )*

        /// The names of the limits types, in the order of their constructors.
        pub(crate) const NAMES: [&str; [$($name),*].len()] = [$($name),*];

        /// The constructor `new_NAME` as a function of its fields `vs`, in order. A call with
        /// the fields of the thread's last call gives back its value.
        pub(crate) fn maker(name: &str) -> Option<fn(&mut dyn Iterator<Item = Value>) -> Value> {
            $(if name == concat!("new_", $name) {
                fn make(vs: &mut dyn Iterator<Item = Value>) -> Value {
                    thread_local! {
                        static LAST: RefCell<Option<($ty, Value)>> = const { RefCell::new(None) };
                    }
                    $(let $field = <$ft as Field>::read(&vs.next().expect(stringify!($field)));)*
                    LAST.with_borrow_mut(|l| match l {
                        Some((o, v)) if true $(&& Field::same(&o.$field, &$field))* => v.clone(),
                        _ => {
                            let o = $ty::new($($field),*);
                            let v = Value::Foreign(Obj::new(o));
                            *l = Some((o, v.clone()));
                            v
                        }
                    })
                }
                return Some(make);
            })*
            None
        }
    };
}

/// The built-in `new_NAME` declared `sig`.
pub(crate) fn constructor(sig: &'static Sig) -> Option<Impl> {
    let make = maker(&sig.name)?;
    Some(Impl::native(move |a, last, env| Ok(make(&mut arguments(sig, a, last.get(), env).into_iter()))))
}

/// The arguments of a call of the constructor declared `sig`: those written before the last,
/// read by the types of their parameters, then `last`.
fn arguments(sig: &Sig, a: &[crate::lang::ast::Pipe], last: &Value, env: &Env) -> Vec<Value> {
    let mut vs: Vec<Value> = a.iter().enumerate().map(|(i, p)| match sig.param(i).map(|p| &p.ty) {
        Some(Ty::Num) => Value::Num(env.value(p, last)),
        _ => env.list_of(p, last),
    }).collect();
    vs.push(last.clone());
    vs
}

lims! {
    /// The limits of the T-function proofs (`tfunc`, `lowbits`): most carries, most reachable
    /// carry states per bit, the largest constant multiplier (or its negation) expanded into
    /// adders.
    ProofLims "proof_lims" { max_carries: usize, max_states: usize, max_factor: u64 }
    /// `tfunc`, `tfunc_whole`, `replaceable`: the lookup of subterms over few variables.
    TfuncLims "tfunc_lims" { max_vars: usize, max_size: usize, points: usize, max_try: usize, proof: ProofLims }
    /// `lowbits` and the passes that follow known bits (`cut_products`, `simplify_rebuilt`,
    /// `over_products`, `selects`, `polish_recombine`).
    LowbitsLims "lowbits_lims" {
        max_bits: u32,
        max_context_bits: u32,
        narrow_context_bits: u32,
        max_try: usize,
        max_values: usize,
        max_product_bits: u32,
        budget: u64,
        wide_budget: u64,
        max_low_rebuild: usize,
        refine_bits: u32,
        max_refine_bits: u32,
        refine_budget: u64,
        max_factor_terms: usize,
        proof: ProofLims,
    }
    /// `split_bits`, which finds the factors to split on by known bits.
    SplitLims "split_lims" { splits: usize, depth: usize, runs: usize, max_unknown_bits: u32, lowbits: LowbitsLims }
    /// The search of the shortest bitwise expressions over 4 to 6 variables (`decompose`).
    DecLims "dec_lims" { max_vars: usize, min_free_size: usize, max_free_classes: usize, fill_max_vars: u32, xor_max_shared: u32 }
    /// The sizes of the linear regions rebuilt and evaluated whole, and how many results the
    /// memos of the regions keep.
    RegionLims "region_lims" { max_leaves: usize, max_wide_leaves: usize, used_leaves_budget: usize, memo_contexts: usize }
    /// The rebuilds of a linear region from its values (`rebuild_values`, `common_multiple`,
    /// `related_leaves`, `one_wide_term`, and those of `semi_linear`).
    LinearLims "linear_lims" {
        common_multiple_min: u64,
        common_multiple_tries: usize,
        overlap_max_values: usize,
        overlap_max_choices: usize,
        overlap_max_terms: usize,
        related_rebuilds: usize,
        related_leaves_max_arith: usize,
        region: RegionLims,
        dec: DecLims,
    }
    /// `semi_linear`, with the bitwise expressions with free constants it searches.
    SemiLims "semi_lims" {
        bit_splits: usize,
        split_max_combos: usize,
        half_flips: usize,
        max_merges: usize,
        max_code_groups: usize,
        shapes_max_size: usize,
        pairs_max_groups: usize,
        pairs_budget: usize,
        pairs_max_size: usize,
        pairs_max_scales: usize,
        pairs_max_carries: usize,
        linear: LinearLims,
    }
    /// The block rebuilds of the conjunction basis, `small_blocks` and `wide_blocks`.
    BlockLims "block_lims" {
        leaves: usize,
        combos: usize,
        max_block: u32,
        descent_rounds: usize,
        spread_points: usize,
        wide_max_term_leaves: usize,
        wide_max_block: usize,
        wide_steps: usize,
        wide_max_tables: usize,
        wide_max_wide_tables: usize,
        wide_max_functions: usize,
        wide_cache_size: usize,
        wide_descent_rounds: usize,
        wide_min_ratio: usize,
        region: RegionLims,
        dec: DecLims,
    }
    /// The passes over wide regions in parts: `clustered`, `cluster_regions`, `peel`.
    WideLims "wide_lims" { cluster_depth: usize, peel_min_size: usize, peel_spread_points: usize, region: RegionLims }
    /// `poly_mba`.
    PolyLims "poly_lims" {
        max_monos: usize,
        monos_per_node: usize,
        factor_tries: usize,
        max_factor_monos: usize,
        max_factor_vars: usize,
        max_pivots: usize,
        max_roots: usize,
        max_factor_steps: usize,
        max_solutions: usize,
        max_shifted: usize,
        max_shifted_monos: usize,
        shifted_rest_ratio: usize,
        max_atoms: usize,
        max_masked_monos: usize,
        masked_monos_ratio: usize,
        max_masked_size: usize,
        builds: usize,
        branch_monos: usize,
        region: RegionLims,
    }
    /// `relate` and `unify_operands`; `relate` compares forms by their `poly_mba` monomials.
    RelateLims "relate_lims" {
        related: usize,
        max_written_out: usize,
        max_free_product: usize,
        max_parts: usize,
        wide_max_percent: usize,
        unify_operands_max_leaves: usize,
        region: RegionLims,
        poly: PolyLims,
    }
    /// The polish passes `join_constants`, `join_linear` and `shift_cases`.
    PolishLims "polish_lims" {
        join_constants_max_leaves: usize,
        join_constants_max_sets: usize,
        join_linear_max_groups: usize,
        join_linear_near_slack: usize,
        join_linear_near_moves: usize,
        join_linear_max_near_groups: usize,
        shift_cases_depth: usize,
        shift_cases_max_size: usize,
        shift_cases_amounts: usize,
        region: RegionLims,
    }
    /// The minimality proofs (`minimal`, `take_minimal`).
    MinimalLims "minimal_lims" { points: usize, lanes: usize, budget: usize, max_vars: usize, max_size_4bit: usize, max_size_8bit: usize }
}

/// The value the function `mba.T::NAME` makes after `(import "mba")` and the `--passes`
/// items `spec`, for tests that call the passes directly.
#[cfg(test)]
pub(crate) fn of_spec<T: Foreign + Copy>(spec: &str) -> T {
    let (source, _) = crate::cli::passes::translate(spec).unwrap();
    let out = crate::lang::run(&format!("(import \"mba\")\n{source}0 | mba.{}", T::NAME), &[]).unwrap();
    of::<T>(&out.value.unwrap()).unwrap()
}

/// `of_spec` of the default program.
#[cfg(test)]
pub(crate) fn default<T: Foreign + Copy>() -> T {
    of_spec("")
}
