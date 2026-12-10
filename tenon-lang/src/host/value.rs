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
    /// The name of its type, `NAME` unless one Rust type holds values of several (`rt::Held`).
    fn type_name(&self) -> &'static str {
        Self::NAME
    }
}

/// The object-safe form of `Foreign`.
trait Object: Any {
    fn as_any(&self) -> &dyn Any;
    fn into_any(self: Box<Self>) -> Box<dyn Any>;
    fn same_as(&self, o: &dyn Object) -> bool;
    fn show(&self) -> String;
    fn type_name(&self) -> &'static str;
}

impl<T: Foreign> Object for T {
    #[inline]
    fn as_any(&self) -> &dyn Any {
        self
    }

    #[inline]
    fn into_any(self: Box<Self>) -> Box<dyn Any> {
        self
    }

    fn same_as(&self, o: &dyn Object) -> bool {
        o.as_any().downcast_ref::<T>().is_some_and(|o| self.same(o))
    }

    fn show(&self) -> String {
        Foreign::show(self)
    }

    fn type_name(&self) -> &'static str {
        Foreign::type_name(self)
    }
}

/// A foreign value, shared.
#[derive(Clone)]
pub struct Obj(Rc<Box<dyn Object>>);

impl Obj {
    #[inline]
    pub fn new<T: Foreign>(v: T) -> Obj {
        Obj(Rc::new(Box::new(v)))
    }

    #[inline]
    pub fn get<T: Foreign>(&self) -> Option<&T> {
        self.0.as_any().downcast_ref::<T>()
    }

    /// Its value of type `T`, moved out where nothing else holds it.
    #[inline]
    pub(crate) fn take<T: Foreign + Clone>(self) -> T {
        let found = match Rc::try_unwrap(self.0) {
            Ok(b) => b.into_any().downcast::<T>().ok().map(|b| *b),
            Err(rc) => rc.as_any().downcast_ref::<T>().cloned(),
        };
        found.unwrap_or_else(|| unreachable!("a value of type {}, which the check gives", T::NAME))
    }

    /// Whether nothing else holds it.
    #[inline]
    pub(crate) fn only(&self) -> bool {
        Rc::strong_count(&self.0) == 1
    }

    /// The same object, or values of one type its `same` takes for equal.
    #[inline]
    pub fn same(&self, o: &Obj) -> bool {
        Rc::ptr_eq(&self.0, &o.0) || self.0.same_as(&**o.0)
    }

    pub fn show(&self) -> String {
        self.0.show()
    }

    /// The name of its type.
    pub fn type_name(&self) -> &'static str {
        self.0.type_name()
    }
}
