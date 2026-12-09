//! Hash tables with rustc-hash's FxHash, for tables that need no resistance to chosen keys.

pub type FastMap<K, V> = rustc_hash::FxHashMap<K, V>;
pub type FastSet<K> = rustc_hash::FxHashSet<K>;
