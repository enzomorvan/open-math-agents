import Mathlib

/-!
# A194697: a(n) = 2*A194695(n)

Source: https://oeis.org/A194697

Statement:
Conjecture: a(n) is the number of toothpicks or D-toothpicks added to the structure of
A194442 (the D-toothpick narrow triangle of the second kind) at stage 2^k + n, as k
tends to infinity. Equivalently the rows of A194443, written as a triangle, converge to
this sequence.

Conventions:
- The cellular automaton (segments, exposed endpoints, the 135-degree branching rule and
  the non-overlapping / non-crossing rules of the D-toothpick structures of the second
  kind) is the one already used on main for A194433, credit @julianibarz; it reproduces
  the 57 listed terms of A194271 when started from a single D-toothpick. The only
  addition here is a region: a candidate segment is discarded unless both of its
  endpoints lie in the region.
- OEIS gives no formal definition of the narrow triangle or of the corner; both are
  taken from the author's illustrations and fixed by the listed data.
- Narrow triangle (A194442, A194443): the seed is the D-toothpick joining (0, 0) and
  (1, 1). The region is the wedge between the lines x = 2y + 3 and y = 2x + 3, cut by
  x + y >= 1 so that nothing grows backwards from the apex (0, 0). With this region
  narrowAdded reproduces the 68 listed terms of A194443 (offset 0).
- Corner (A194694, A194695): after stage 2^k the narrow triangle is closed by a
  staircase of unit toothpicks whose only exposed endpoints are its two ends, and
  growth restarts from each end. The corner is that restart seen from one end P = (0, 0):
  the seed is a staircase wall running up and to the left from P, and the region is the
  half-plane x <= 2y + 3 (the wedge line through the triangle corner). The wall has L
  steps and is closed by a unit square at its far end, so that P is its only exposed
  endpoint. Growth advances at most one lattice step per stage, hence the far end
  cannot influence stage n when L >= n + 2; cornerAdded n uses L = n + 2. With these
  conventions cornerAdded reproduces the 19 listed terms of A194695 (offset 1).
- a(n) = 2 * cornerAdded n, offset 1: 4, 4, 8, 12, 16, 16, 22, 32, 26, 20, 24, 40, ...
- The phrase as k tends to infinity is read as: for each n >= 1 the value at stage 2^k + n is
  equal to a(n) for all sufficiently large k.
-/

namespace OMA.S_oeis_a194697

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the other diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidate segments proposed from all exposed (degree-1) endpoints of S. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates inside the region R that neither duplicate an existing segment nor cross
an existing diagonal. -/
def freeCandidates (R : Point → Bool) (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    R e.1 = true ∧ R e.2 = true ∧ e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (R : Point → Bool) (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates R S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the structure by one stage inside the region R. -/
def step (R : Point → Bool) (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges R S

/-- Region of the narrow triangle: the wedge between x = 2y + 3 and y = 2x + 3, with
nothing behind the apex (0, 0). -/
def narrowRegion (p : Point) : Bool :=
  decide (p.1 ≤ 2 * p.2 + 3) && decide (p.2 ≤ 2 * p.1 + 3) &&
    (decide (1 ≤ p.1 + p.2) || decide (p = (0, 0)))

/-- The narrow triangle (A194442) after stage n; stage 1 is a single D-toothpick. -/
def narrowAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {mkEdge (0, 0) (1, 1)}
  | n + 2 => step narrowRegion (narrowAt (n + 1))

/-- A194443(n): number of toothpicks and D-toothpicks added to the narrow triangle at stage n. -/
def narrowAdded : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (addedEdges narrowRegion (narrowAt (n + 1))).card

/-- Region of the corner: the half-plane x <= 2y + 3. -/
def cornerRegion (p : Point) : Bool :=
  decide (p.1 ≤ 2 * p.2 + 3)

/-- Staircase wall of L steps running up and to the left from the exposed end (0, 0),
closed at its far end (-L, L) by a unit square. -/
def cornerWall (L : ℕ) : Finset Edge :=
  ((Finset.range L).biUnion fun j =>
    {mkEdge (-(j : ℤ) - 1, (j : ℤ)) (-(j : ℤ), (j : ℤ)),
     mkEdge (-(j : ℤ) - 1, (j : ℤ)) (-(j : ℤ) - 1, (j : ℤ) + 1)}) ∪
  {mkEdge (-(L : ℤ), (L : ℤ)) (-(L : ℤ) - 1, (L : ℤ)),
   mkEdge (-(L : ℤ) - 1, (L : ℤ)) (-(L : ℤ) - 1, (L : ℤ) + 1),
   mkEdge (-(L : ℤ) - 1, (L : ℤ) + 1) (-(L : ℤ), (L : ℤ) + 1),
   mkEdge (-(L : ℤ), (L : ℤ) + 1) (-(L : ℤ), (L : ℤ))}

/-- The corner structure with a wall of L steps after stage n (stage 0 is the bare wall). -/
def cornerAt (L : ℕ) : ℕ → Finset Edge
  | 0 => cornerWall L
  | n + 1 => step cornerRegion (cornerAt L n)

/-- A194695(n) for n >= 1: number of toothpicks and D-toothpicks added to the corner at stage n. -/
def cornerAdded : ℕ → ℕ
  | 0 => 0
  | n + 1 => (addedEdges cornerRegion (cornerAt (n + 3) n)).card

/-- A194697(n) = 2 * A194695(n). -/
def a (n : ℕ) : ℕ := 2 * cornerAdded n

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → narrowAdded (2 ^ k + n) = a n := by
  sorry

end OMA.S_oeis_a194697
