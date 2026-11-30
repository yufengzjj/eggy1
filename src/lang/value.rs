//! Foreign values: Rust values of a library that the language holds, passes and puts in
//! lists without knowing what they are.

use std::any::Any;
use std::rc::Rc;

/// A library's Rust type as a value of the language: `same` tells equal elements apart in
/// lists (`distinct`, `first`), `show` writes one for `print`.
pub trait Foreign: Any {
    /// The name the library registers the type by (`term`).
    const NAME: &'static str;
    fn same(&self, o: &Self) -> bool;
    fn show(&self) -> String;
}

/// The object-safe form of `Foreign`.
trait Object: Any {
    fn as_any(&self) -> &dyn Any;
    fn same_as(&self, o: &dyn Object) -> bool;
    fn show(&self) -> String;
    fn type_name(&self) -> &'static str;
}

impl<T: Foreign> Object for T {
    #[inline]
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn same_as(&self, o: &dyn Object) -> bool {
        o.as_any().downcast_ref::<T>().is_some_and(|o| self.same(o))
    }

    fn show(&self) -> String {
        Foreign::show(self)
    }

    fn type_name(&self) -> &'static str {
        T::NAME
    }
}

/// A foreign value, shared.
#[derive(Clone)]
pub struct Obj(Rc<dyn Object>);

impl Obj {
    #[inline]
    pub fn new<T: Foreign>(v: T) -> Obj {
        Obj(Rc::new(v))
    }

    #[inline]
    pub fn get<T: Foreign>(&self) -> Option<&T> {
        self.0.as_any().downcast_ref::<T>()
    }

    /// The same object, or values of one type its `same` takes for equal.
    #[inline]
    pub fn same(&self, o: &Obj) -> bool {
        Rc::ptr_eq(&self.0, &o.0) || self.0.same_as(&*o.0)
    }

    pub fn show(&self) -> String {
        self.0.show()
    }

    /// The name of its type.
    pub fn type_name(&self) -> &'static str {
        self.0.type_name()
    }
}
