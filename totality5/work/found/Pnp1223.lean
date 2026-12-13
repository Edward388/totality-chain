/-
  T330 piece 1223. found/Pnp1223 -- predecessors in G - J lie in a block cone (route (a)-2, step
  (vii), PNP_MAP note 91 progress 24, steps S1, S4 and S8 core of the PPST segregator theorem: a
  graph is a list of pages (Pnp762); Pre G J u v says u is a predecessor of v along edges whose ends
  avoid J. Blocks are the values of a block map bk; the in-arcs of block Y are the blocks of the
  sources of edges into vertices of Y below N, sources outside A, without repeats (dd), dropped when
  more than k distinct ones below M (bad) and restricted to good blocks. If every edge of G - J either stays in one block
  or moves forward between coarse blocks (map bk'), and J contains A and every vertex of a bad
  block, then a predecessor u of v (v < N) has its block in the cone of depth s of the block of v,
  with bk' u + s <= bk' v (pre_cone)).

  Edge, Pre, memB, dd, rng, srcs, rawIn, ib, cntB, bad, filt, arcs; memB_of, memB_true, mem_dd, mem_filt,
  len_filt, mem_rng, len_filt_rng, ib_and, cnt_and, len_arcs, ne_beq, mem_srcs, mem_rawIn, mem_arcs, pre_lt,
  pre_cone.
    * Edge, Pre, rawIn, cntB, bad, arcs; len_filt_rng, len_arcs, mem_rawIn, mem_arcs, pre_lt, pre_cone.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1222
import found.Pnp678
import found.Pnp737

namespace Found.Pnp1223

open Found.Pnp1222 (catMap cone mem_catMap cone_comp cone_head cone_add)
open Found.Pnp677 (beq_eq)
open Found.Pnp678 (beq_self)

/-- An edge u -> v of the graph: some page maps v to u. -/
def Edge (G : List (Nat -> Option Nat)) (u v : Nat) : Prop :=
  Exists fun pg => pg ∈ G /\ pg v = some u

/-- u is a predecessor of v in G - J. -/
inductive Pre (G : List (Nat -> Option Nat)) (J : Nat -> Bool) : Nat -> Nat -> Prop
  | edge (u v : Nat) : Edge G u v -> J u = false -> J v = false -> Pre G J u v
  | trans (u w v : Nat) : Pre G J u w -> Pre G J w v -> Pre G J u v

def memB (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: l => Nat.beq y x || memB x l

/-- Without repeats. -/
def dd : List Nat -> List Nat
  | [] => []
  | x :: l => match memB x (dd l) with
    | true => dd l
    | false => x :: dd l

def rng : Nat -> List Nat
  | 0 => []
  | n + 1 => n :: rng n

/-- Blocks of the sources of edges into vertex b, sources outside A and outside block Y. -/
def srcs (A : Nat -> Bool) (bk : Nat -> Nat) (Y b : Nat) : List (Nat -> Option Nat) -> List Nat
  | [] => []
  | pg :: G => (match pg b with
      | none => []
      | some a => match A a with
        | true => []
        | false => match Nat.beq (bk a) Y with
          | true => []
          | false => [bk a]) ++ srcs A bk Y b G

/-- Blocks of the sources of edges into block Y (vertices below N), sources outside A. -/
def rawIn (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N Y : Nat) : List Nat :=
  catMap (fun b => match Nat.beq (bk b) Y with
    | false => []
    | true => srcs A bk Y b G) (rng N)

/-- 1 when b holds. -/
def ib (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

/-- The number of X below M with p X. -/
def cntB (p : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | M + 1 => cntB p M + ib (p M)

/-- Block Y is bad when more than k blocks below M have an arc into it. -/
def bad (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N M k Y : Nat) : Bool :=
  Nat.blt k (cntB (fun X => memB X (rawIn G A bk N Y)) M)

def filt (p : Nat -> Bool) : List Nat -> List Nat
  | [] => []
  | x :: l => match p x with
    | true => x :: filt p l
    | false => filt p l

/-- The in-arcs of block Y. -/
def arcs (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N M k Y : Nat) : List Nat :=
  match bad G A bk N M k Y with
  | true => []
  | false => filt (fun X => memB X (rawIn G A bk N Y) && !(bad G A bk N M k X)) (rng M)

theorem memB_of (x : Nat) : forall l : List Nat, x ∈ l -> memB x l = true
  | [], h => nomatch h
  | y :: l, h => by
    cases h with
    | head => show (Nat.beq x x || memB x l) = true; rw [beq_self]; rfl
    | tail _ h' => show (Nat.beq y x || memB x l) = true; rw [memB_of x l h']; cases Nat.beq y x <;> rfl

theorem memB_true (y : Nat) : forall l : List Nat, memB y l = true -> y ∈ l
  | [], h => Bool.noConfusion h
  | z :: l, h => by
    cases e : Nat.beq z y with
    | true => rw [beq_eq z y e]; exact List.Mem.head _
    | false =>
      have h' : (Nat.beq z y || memB y l) = true := h
      rw [e] at h'
      exact List.Mem.tail _ (memB_true y l h')

theorem mem_dd (x : Nat) : forall l : List Nat, x ∈ l -> x ∈ dd l
  | [], h => nomatch h
  | y :: l, h => by
    cases e : memB y (dd l) with
    | true =>
      have k : dd (y :: l) = dd l := by
        show (match memB y (dd l) with | true => dd l | false => y :: dd l) = dd l
        rw [e]
      rw [k]
      cases h with
      | head => exact memB_true _ (dd l) e
      | tail _ h' => exact mem_dd x l h'
    | false =>
      have k : dd (y :: l) = y :: dd l := by
        show (match memB y (dd l) with | true => dd l | false => y :: dd l) = y :: dd l
        rw [e]
      rw [k]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_dd x l h')

theorem mem_filt (p : Nat -> Bool) (x : Nat) (hp : p x = true) : forall l : List Nat, x ∈ l -> x ∈ filt p l
  | [], h => nomatch h
  | y :: l, h => by
    cases e : p y with
    | true =>
      have k : filt p (y :: l) = y :: filt p l := by
        show (match p y with | true => y :: filt p l | false => filt p l) = _
        rw [e]
      rw [k]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_filt p x hp l h')
    | false =>
      have k : filt p (y :: l) = filt p l := by
        show (match p y with | true => y :: filt p l | false => filt p l) = _
        rw [e]
      rw [k]
      cases h with
      | head => rw [hp] at e; exact Bool.noConfusion e
      | tail _ h' => exact mem_filt p x hp l h'

theorem len_filt (p : Nat -> Bool) : forall l : List Nat, (filt p l).length <= l.length
  | [] => Nat.le_refl _
  | y :: l => by
    cases e : p y with
    | true =>
      have k : filt p (y :: l) = y :: filt p l := by
        show (match p y with | true => y :: filt p l | false => filt p l) = _
        rw [e]
      rw [k]
      exact Nat.succ_le_succ (len_filt p l)
    | false =>
      have k : filt p (y :: l) = filt p l := by
        show (match p y with | true => y :: filt p l | false => filt p l) = _
        rw [e]
      rw [k]
      exact Nat.le_succ_of_le (len_filt p l)

theorem mem_rng (x : Nat) : forall N, x < N -> x ∈ rng N
  | 0, h => absurd h (Nat.not_lt_zero x)
  | N + 1, h => by
    cases Found.Pnp737.lt_succ_cases' x N h with
    | inl l => exact List.Mem.tail _ (mem_rng x N l)
    | inr e => rw [e]; exact List.Mem.head _

theorem len_filt_rng (p : Nat -> Bool) : forall M, (filt p (rng M)).length = cntB p M
  | 0 => rfl
  | M + 1 => by
    cases e : p M with
    | true =>
      have k : filt p (rng (M + 1)) = M :: filt p (rng M) := by
        show (match p M with | true => M :: filt p (rng M) | false => filt p (rng M)) = _
        rw [e]
      rw [k]
      show (filt p (rng M)).length + 1 = cntB p M + ib (p M)
      rw [e, len_filt_rng p M]; rfl
    | false =>
      have k : filt p (rng (M + 1)) = filt p (rng M) := by
        show (match p M with | true => M :: filt p (rng M) | false => filt p (rng M)) = _
        rw [e]
      rw [k]
      show (filt p (rng M)).length = cntB p M + ib (p M)
      rw [e, len_filt_rng p M]; rfl

theorem ib_and (a b : Bool) : ib (a && b) <= ib a := by
  cases a with
  | false => exact Nat.le_refl 0
  | true => cases b with
    | true => exact Nat.le_refl 1
    | false => exact Nat.zero_le 1

theorem cnt_and (p q : Nat -> Bool) : forall M, cntB (fun X => p X && q X) M <= cntB p M
  | 0 => Nat.le_refl 0
  | M + 1 => Nat.add_le_add (cnt_and p q M) (ib_and (p M) (q M))

theorem len_arcs (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N M k Y : Nat) :
    (arcs G A bk N M k Y).length <= k := by
  cases e : bad G A bk N M k Y with
  | true =>
    have k' : arcs G A bk N M k Y = [] := by
      show (match bad G A bk N M k Y with | true => [] | false => _) = []
      rw [e]
    rw [k']; exact Nat.zero_le _
  | false =>
    have k' : arcs G A bk N M k Y =
        filt (fun X => memB X (rawIn G A bk N Y) && !(bad G A bk N M k X)) (rng M) := by
      show (match bad G A bk N M k Y with | true => [] | false => _) = _
      rw [e]
    rw [k', len_filt_rng]
    have hb : Nat.ble (k + 1) (cntB (fun X => memB X (rawIn G A bk N Y)) M) = false := e
    exact Nat.le_trans (cnt_and _ _ M) (Nat.le_of_lt_succ (Found.Pnp677.ble_lt _ _ hb))

theorem ne_beq (a b : Nat) (h : Not (a = b)) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_eq a b e) h

theorem mem_srcs (A : Nat -> Bool) (bk : Nat -> Nat) (Y b u : Nat) (hA : A u = false) (hY : Not (bk u = Y)) :
    forall (G : List (Nat -> Option Nat)) (pg : Nat -> Option Nat), pg ∈ G -> pg b = some u -> bk u ∈ srcs A bk Y b G
  | [], _, h, _ => nomatch h
  | pg' :: G, pg, h, hu => by
    cases h with
    | head =>
      show bk u ∈ ((match pg' b with
        | none => []
        | some a => match A a with
          | true => []
          | false => match Nat.beq (bk a) Y with
            | true => []
            | false => [bk a]) ++ srcs A bk Y b G)
      rw [hu]
      show bk u ∈ ((match A u with
          | true => []
          | false => match Nat.beq (bk u) Y with
            | true => []
            | false => [bk u]) ++ srcs A bk Y b G)
      rw [hA]
      show bk u ∈ ((match Nat.beq (bk u) Y with
            | true => []
            | false => [bk u]) ++ srcs A bk Y b G)
      rw [ne_beq _ _ hY]
      exact List.Mem.head _
    | tail _ h' => exact Found.Pnp714.mem_r _ _ (mem_srcs A bk Y b u hA hY G pg h' hu)

theorem mem_rawIn (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N u v : Nat) (hv : v < N)
    (he : Edge G u v) (hA : A u = false) (hY : Not (bk u = bk v)) : bk u ∈ rawIn G A bk N (bk v) := by
  obtain ⟨pg, hpg, hu⟩ := he
  refine mem_catMap _ (bk u) (rng N) v (mem_rng v N hv) ?_
  show bk u ∈ (match Nat.beq (bk v) (bk v) with | false => [] | true => srcs A bk (bk v) v G)
  rw [beq_self]
  exact mem_srcs A bk (bk v) v u hA hY G pg hpg hu

theorem mem_arcs (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N M k u v : Nat) (hv : v < N)
    (hM : bk u < M) (he : Edge G u v) (hA : A u = false) (hY : Not (bk u = bk v))
    (hbu : bad G A bk N M k (bk u) = false) (hbv : bad G A bk N M k (bk v) = false) :
    bk u ∈ arcs G A bk N M k (bk v) := by
  have k' : arcs G A bk N M k (bk v) =
      filt (fun X => memB X (rawIn G A bk N (bk v)) && !(bad G A bk N M k X)) (rng M) := by
    show (match bad G A bk N M k (bk v) with | true => [] | false => _) = _
    rw [hbv]
  rw [k']
  refine mem_filt _ (bk u) ?_ _ (mem_rng _ M hM)
  show (memB (bk u) (rawIn G A bk N (bk v)) && !(bad G A bk N M k (bk u))) = true
  rw [memB_of _ _ (mem_rawIn G A bk N u v hv he hA hY), hbu]; rfl

theorem pre_lt (G : List (Nat -> Option Nat)) (J : Nat -> Bool) (hG : forall pg, pg ∈ G -> forall j w, pg j = some w -> w < j) :
    forall u v, Pre G J u v -> u < v
  | _, _, .edge u v he _ _ => match he with
    | ⟨pg, hpg, hu⟩ => hG pg hpg v u hu
  | _, _, .trans u w v h1 h2 => Nat.lt_trans (pre_lt G J hG u w h1) (pre_lt G J hG w v h2)

/-- Predecessors in G - J lie in a block cone. -/
theorem pre_cone (G : List (Nat -> Option Nat)) (J A : Nat -> Bool) (bk bk' : Nat -> Nat) (N M k : Nat)
    (hG : forall pg, pg ∈ G -> forall j w, pg j = some w -> w < j)
    (hJA : forall x, J x = false -> A x = false) (hJB : forall x, J x = false -> bad G A bk N M k (bk x) = false)
    (hM : forall x, x < N -> bk x < M)
    (hstep : forall u v, Edge G u v -> J u = false -> J v = false -> v < N ->
      (bk u = bk v /\ bk' u <= bk' v) \/ (Not (bk u = bk v) /\ bk' u < bk' v)) :
    forall u v, Pre G J u v -> v < N ->
      Exists fun s => bk' u + s <= bk' v /\ bk u ∈ cone (arcs G A bk N M k) s (bk v)
  | _, _, .edge u v he hu hv, hN => by
    cases hstep u v he hu hv hN with
    | inl e => exact ⟨0, e.2, by rw [e.1]; exact List.Mem.head _⟩
    | inr l =>
      refine ⟨1, l.2, List.Mem.tail _ (mem_catMap _ (bk u) _ (bk u) ?_ (List.Mem.head _))⟩
      exact mem_arcs G A bk N M k u v hN (hM u (Nat.lt_trans (pre_lt G J hG u v (Pre.edge u v he hu hv)) hN)) he (hJA u hu) l.1 (hJB u hu) (hJB v hv)
  | _, _, .trans u w v h1 h2, hN => by
    obtain ⟨s2, hs2, m2⟩ := pre_cone G J A bk bk' N M k hG hJA hJB hM hstep w v h2 hN
    obtain ⟨s1, hs1, m1⟩ := pre_cone G J A bk bk' N M k hG hJA hJB hM hstep u w h1
      (Nat.lt_trans (pre_lt G J hG w v h2) hN)
    refine ⟨s1 + s2, ?_, cone_comp _ s1 s2 _ _ _ m2 m1⟩
    have e : bk' u + (s1 + s2) = (bk' u + s1) + s2 := (Nat.add_assoc _ _ _).symm
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_right hs1 s2) hs2

end Found.Pnp1223
#print axioms Found.Pnp1223.memB_of
#print axioms Found.Pnp1223.memB_true
#print axioms Found.Pnp1223.mem_dd
#print axioms Found.Pnp1223.mem_filt
#print axioms Found.Pnp1223.len_filt
#print axioms Found.Pnp1223.mem_rng
#print axioms Found.Pnp1223.len_filt_rng
#print axioms Found.Pnp1223.ib_and
#print axioms Found.Pnp1223.cnt_and
#print axioms Found.Pnp1223.len_arcs
#print axioms Found.Pnp1223.ne_beq
#print axioms Found.Pnp1223.mem_srcs
#print axioms Found.Pnp1223.mem_rawIn
#print axioms Found.Pnp1223.mem_arcs
#print axioms Found.Pnp1223.pre_lt
#print axioms Found.Pnp1223.pre_cone
