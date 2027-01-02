# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Compute the first three positive terms of the shift-one example. | Section 8 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Let $n$ be a nonzero integer and $a<b<c$ positive integers. Put $T=(10\|n\|)^6$ and $H=\max\{c,T\}$. The members of $N_n(a,b,c)$ strictly above $H$ form a finite set of size at most $13$. | Lean proof assuming Bennett, Thm. 3.2 Nonzero integer shift and three increasing positive integers. Bennett’s simultaneous approximation theorem is assumed. | none named |
| For positive integers $a<b<c$, the members of $N_1(a,b,c)$ strictly above $c$ form a finite set of size at most $13$. | Lean proof assuming Bennett, Thm. 3.2 Three increasing positive integers and shift one. Bennett’s simultaneous approximation theorem is assumed. | none named |
| For $s,t\ge16$ the graph $G_1$ contains no $K_{s,t}$, even as an ordinary subgraph. | Lean proof assuming Bennett, Thm. 3.2 Each part has at least sixteen vertices. Bennett’s simultaneous approximation theorem is assumed. | none named |
| For any finite set $V$ of positive integers and all $s,t\ge16$, the induced graph $D(V)$ contains no $K_{s,t}$ as a subgraph. | Lean proof assuming Bennett, Thm. 3.2 Finite positive label set and both parts of size at least sixteen. Bennett’s simultaneous approximation theorem is assumed. | none named |
| For $n\ne0$ integral, let $A,B$ be nonempty finite sets of positive integers, possibly overlapping, with $uv+n$ square for all $u\in A,v\in B$. Then \[ \min\{\|A\|,\|B\|\}\le34153\log(2+\|n\|), \] where the logarithm is natural. | Lean proof assuming Bennett, Thm. 3.2 Nonzero integer shift and two nonempty finite positive label sets with every shifted cross product square, allowing overlap. Bennett’s simultaneous approximation theorem is assumed. | none named |
| For any finite set $V$ of positive integers, with $m=\|V\|$, the graph $D(V)$ has at most $2m+15^{1/3}m^{5/3}$ edges. | Lean proof assuming Bennett, Thm. 3.2 Any finite set of positive integers, including the empty set. Bennett’s simultaneous approximation theorem is assumed. | none named |
| For every such $V$, including the empty set, $D(V)$ has a proper vertex colouring with some integer number of colours $k\le5+5m^{2/3}$. | Lean proof assuming Bennett, Thm. 3.2 A finite positive label set of arbitrary cardinality. Bennett’s simultaneous approximation theorem is assumed. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v4 of the paper.

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c6b99312879912a4071c4eab4d05847e954ccfb3c0b6322a5a8bda7047bd192c`; of this copy: `47dc099e671a1ae4d058f6ab168bd56e5de4c97ab0f527de66ff670a402f8ef2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
