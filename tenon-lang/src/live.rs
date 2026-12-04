//! Counts of the objects a program's reading, check and run make, by kind, on the thread that
//! made or freed them; tests compare them before and after. Nothing is counted outside tests.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Cell,
    CallDicts,
    Wraps,
    TyCell,
    Joint,
    RoleCall,
    Builtin,
    Def,
    ImplDef,
    Solved,
    Code,
}

impl Kind {
    #[cfg(test)]
    pub(crate) const ALL: [Kind; 11] = [
        Kind::Cell, Kind::CallDicts, Kind::Wraps, Kind::TyCell, Kind::Joint, Kind::RoleCall,
        Kind::Builtin, Kind::Def, Kind::ImplDef, Kind::Solved, Kind::Code,
    ];
}

#[cfg(test)]
thread_local! {
    static LIVE: std::cell::RefCell<[i64; Kind::ALL.len()]> = const { std::cell::RefCell::new([0; Kind::ALL.len()]) };
}

#[inline]
pub(crate) fn made(_k: Kind) {
    #[cfg(test)]
    LIVE.with(|l| l.borrow_mut()[_k as usize] += 1);
}

#[inline]
pub(crate) fn freed(_k: Kind) {
    #[cfg(test)]
    let _ = LIVE.try_with(|l| l.borrow_mut()[_k as usize] -= 1);
}

/// The objects made less those freed on this thread, by kind.
#[cfg(test)]
pub(crate) fn counts() -> Vec<(Kind, i64)> {
    LIVE.with(|l| Kind::ALL.iter().map(|k| (*k, l.borrow()[*k as usize])).collect())
}

/// A field that counts the object it is in as one of kind `Kind` while it lives.
pub(crate) struct Counted(Kind);

impl Counted {
    pub(crate) fn new(k: Kind) -> Counted {
        made(k);
        Counted(k)
    }
}

impl Clone for Counted {
    fn clone(&self) -> Counted {
        Counted::new(self.0)
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        freed(self.0);
    }
}

impl PartialEq for Counted {
    fn eq(&self, _: &Counted) -> bool {
        true
    }
}

impl std::fmt::Debug for Counted {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Counted")
    }
}
