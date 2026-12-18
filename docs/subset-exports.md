# Small exports and cache placement

Run a shipped program without this repository. Use the store when searching
for a different implementation, authoring a proof or exporting evidence.
The compiler checks the supplied evidence locally. The content hashes identify
objects and their snapshot membership. They do not establish a mathematical
claim about a program.

## Export a known root

From the knowledge checkout, select one published ID and export it with its
dependencies and authentication paths.

~~~sh
python3 -m ink_knowledge --root . export --sparse \
    --entries 86243c18c177a6a4ff0bcb21910b8beb4d21c77f340f730ee6e6c3a7ef246e76 \
    -o gate.json
~~~

In Python use `Store(root, snapshot).bundle(ids, sparse=True)`. The optional
`snapshot` is the path to a particular pin. A normal open reads the publication
pointer. A historical open can take the exact snapshot file. Neither requires a
discovery query. A legacy publication without a pointer can also read its aliases.

* Ordinary export uses the discovery index when it covers the snapshot.
  Otherwise it follows the ID prefix through the pinned tree. Buckets can
  split locally, so the reader backtracks if the first leaf misses.
* A path is accepted only when the content of every visited node matches its
  digest and the leaf lists the exact ID. The prefix only controls visit order.
  Each object is independently parsed, validated and hashed. No checked
  verdict or shared path survives a sparse export. A later export checks again.
* Sparse mode bypasses the discovery index, even if present. It probes up to
  96 nodes per ID, retains up to 4,096 authenticated nodes for the duration of
  the export and fails on a miss. A miss may mean an older tree layout.
  The ordinary path can fall back to full membership enumeration for that case.
  The optional packed object container can still supply canonical object bytes.
* A selective read validates the requested proof paths. A complete tree audit
  requires `members()` on a fresh store. Rebuilding the discovery index also
  reads all current objects. Known IDs avoid the cost of searching for candidates.

## Keep the discovery index outside the store

~~~sh
python3 -m ink_knowledge --root . --index-dir "$CACHE" rebuild
python3 -m ink_knowledge --root . --index-dir "$CACHE" query --kind rewrite
~~~

Choose a private writable directory for `CACHE`. Python callers can pass
`Store(root, index_dir=cache)`. The file is `store.index_path`, under
`CACHE/ink-knowledge/<digest of the resolved root path>/index.sqlite`.
Separate roots do not overwrite each other's cache. Existing callers retain
`root/index.sqlite`. Opening a store and reading known IDs create no index.
A discovery query for a current publication can build one if missing.
Historical queries can inspect the canonical pin when no index covers it.
Stop readers and writers before discarding a generated index. Keep the
canonical store, signed material, original observations and any packed
objects that are your only copy.

`rebuild --compact` or `rebuild(compact=True)` selects
[SQLite WITHOUT ROWID tables](https://www.sqlite.org/withoutrowid.html)
for four composite keys. A normal rebuild restores the standard layout.
Refreshing either modern layout preserves it. Neither option changes the
publication, the compiler's proof checks or the bundle format.

## Measurements

On an Apple M4 Pro, snapshot
`14edbdd3dea8f2bea214b8badba800a004dfbeffc7c4feb02be8b9a1ad45e739`
contains 30,487 current entries. The sparse paths matched exhaustive
membership for every entry, with 10 to 12 visited nodes per ID. Taking every
257th sorted ID produced 119 byte-identical complete indexed and sparse
exports, including 7,875 object occurrences and 122,345,299 canonical bytes.

| No discovery index, fresh Store per sample | Prior median | Selective median | Tree file reads |
| --- | ---: | ---: | ---: |
| One bit gate root | 120.09 ms | 4.48 ms | 1,293 to 11 |
| Eight bit circuit roots | 129.50 ms | 15.08 ms | 1,293 to 63 |

These are nine local repetitions with warm filesystem caches and instrumented
reads. The indexed single-root median was 4.48 ms before and 4.36 ms after.
Each route read one object for that root and returned the same 37,610 bytes
before the CLI newline. Timing includes opening and preparing a bundle,
including canonical serialization for its size check. It excludes compiler
replay and disk persistence.

Fresh standard and compact rebuilds of the same snapshot contained identical
rows in all 18 tables (1,094,239 rows). File lengths were 681,672,704 and
583,688,192 bytes. Median time over 24 alternating warmed repetitions of
500 forward dependency lookups, 500 reverse lookups and 250 operation
lookups, returning up to 25 IDs per query, rose from 5.62 to 7.33 ms.
Use the compact option when the space saving justifies that tradeoff.
