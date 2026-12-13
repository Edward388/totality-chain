/-
  T330 piece 1228. found/Pnp1228 -- the sources of the light level (route (a)-2, step (vii), PNP_MAP
  note 91 progress 24, step S3 continued: A l u holds when u is the source of a class-l edge into a
  vertex below N; there are at most as many such u below N as class-l edges (srcA_count). An edge
  into a vertex below N whose source is outside A l either stays in one block of level l (then also of
  level l + 1, by nesting) or goes between different blocks of level l and forward between blocks of
  level l + 1 (step_A), which is the step hypothesis of Pnp1223.pre_cone).

  anyG, hit, srcA; anyG_true, anyG_of, le_sumF, ib_hit, ib_srcA, src_sum, srcA_count, not_beq, step_A.
    * srcA; srcA_count, step_A.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1227

namespace Found.Pnp1228

open Found.Pnp677 (sumF beq_eq)
open Found.Pnp678 (sum_congr beq_self)
open Found.Pnp1223 (ib cntB)
open Found.Pnp1225 (exB exB_true exB_of cnt_sum sum_swap sum_le cnt_le1 and_l and_r)
open Found.Pnp1226 (sumG mem_sumG sum_sumG sumG_le)
open Found.Pnp1227 (sep sepK isC ec ecl)

def anyG (p : (Nat -> Option Nat) -> Bool) : List (Nat -> Option Nat) -> Bool
  | [] => false
  | pg :: G => p pg || anyG p G

/-- The edge of page pg into v has source u and class l. -/
def hit (bk : Nat -> Nat -> Nat) (K l u v : Nat) (pg : Nat -> Option Nat) : Bool :=
  match pg v with
  | none => false
  | some w => Nat.beq w u && isC bk K l u v

/-- u is the source of a class-l edge into a vertex below N. -/
def srcA (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N l u : Nat) : Bool :=
  exB (fun v => anyG (fun pg => hit bk K l u v pg) G) N

theorem anyG_true (p : (Nat -> Option Nat) -> Bool) : forall G : List (Nat -> Option Nat),
    anyG p G = true -> Exists fun pg => pg ∈ G /\ p pg = true
  | [], h => Bool.noConfusion h
  | pg :: G, h => by
    cases e : p pg with
    | true => exact ⟨pg, List.Mem.head _, e⟩
    | false =>
      have h' : (p pg || anyG p G) = true := h
      rw [e] at h'
      obtain ⟨q, hq, hp⟩ := anyG_true p G h'
      exact ⟨q, List.Mem.tail _ hq, hp⟩

theorem anyG_of (p : (Nat -> Option Nat) -> Bool) (pg : Nat -> Option Nat) (hp : p pg = true) :
    forall G : List (Nat -> Option Nat), pg ∈ G -> anyG p G = true
  | [], h => nomatch h
  | q :: G, h => by
    show (p q || anyG p G) = true
    cases h with
    | head => rw [hp]; rfl
    | tail _ h' => rw [anyG_of p pg hp G h']; cases p q <;> rfl

theorem le_sumF (f : Nat -> Nat) (i : Nat) : forall n, i < n -> f i <= sumF f n
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    cases Found.Pnp737.lt_succ_cases' i n h with
    | inl l => exact Nat.le_trans (le_sumF f i n l) (Nat.le_add_right _ _)
    | inr e => rw [e]; exact Nat.le_add_left _ _

theorem ib_hit (bk : Nat -> Nat -> Nat) (K l u v : Nat) (pg : Nat -> Option Nat) :
    ib (hit bk K l u v pg) <= sumG (fun q => ib (hit bk K l u v q)) [pg] := Nat.le_add_right _ _

/-- One source u of the light level costs at least one edge. -/
theorem ib_srcA (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N l u : Nat) :
    ib (srcA G bk K N l u) <= sumF (fun v => sumG (fun pg => ib (hit bk K l u v pg)) G) N := by
  cases e : srcA G bk K N l u with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨v, hv, ha⟩ := exB_true _ N e
    obtain ⟨pg, hpg, hh⟩ := anyG_true _ G ha
    refine Nat.le_trans ?_ (le_sumF _ v N hv)
    have k := mem_sumG (fun pg => ib (hit bk K l u v pg)) pg G hpg
    have e2 : ib (hit bk K l u v pg) = 1 := by rw [hh]; rfl
    rw [e2] at k
    exact k

/-- The sources of one edge: at most its class count. -/
theorem src_sum (bk : Nat -> Nat -> Nat) (K l v N : Nat) (pg : Nat -> Option Nat) :
    sumF (fun u => ib (hit bk K l u v pg)) N <= ec bk K l v pg := by
  cases e : pg v with
  | none =>
    have z : forall n, sumF (fun u => ib (hit bk K l u v pg)) n = 0 := fun n => zs e n
    rw [z N]; exact Nat.zero_le _
  | some w =>
    have hc : ec bk K l v pg = ib (isC bk K l w v) := by
      show (match pg v with | none => 0 | some u => ib (isC bk K l u v)) = _
      rw [e]
    rw [hc]
    have c : sumF (fun u => ib (hit bk K l u v pg)) N = cntB (fun u => Nat.beq w u && isC bk K l u v) N := by
      rw [cnt_sum]
      exact sum_congr N (fun u => by
        show ib (match pg v with | none => false | some w => Nat.beq w u && isC bk K l u v) = _
        rw [e])
    rw [c]
    cases ei : isC bk K l w v with
    | true =>
      exact (cnt_le1 _ (fun u1 u2 h1 h2 hl => by
        have e1 := beq_eq _ _ (and_l _ _ h1)
        have e2 := beq_eq _ _ (and_l _ _ h2)
        rw [<- e1, <- e2] at hl
        exact Nat.lt_irrefl w hl) N).1
    | false =>
      have z : forall n, cntB (fun u => Nat.beq w u && isC bk K l u v) n = 0 := fun n => zc ei n
      rw [z N]; exact Nat.zero_le _
where
  zs (e : pg v = none) : forall n, sumF (fun u => ib (hit bk K l u v pg)) n = 0
    | 0 => rfl
    | n + 1 => by
      show sumF (fun u => ib (hit bk K l u v pg)) n + ib (match pg v with | none => false | some w => Nat.beq w n && isC bk K l n v) = 0
      rw [zs e n, e]; rfl
  zc {w : Nat} (ei : isC bk K l w v = false) : forall n, cntB (fun u => Nat.beq w u && isC bk K l u v) n = 0
    | 0 => rfl
    | n + 1 => by
      show cntB (fun u => Nat.beq w u && isC bk K l u v) n + ib (Nat.beq w n && isC bk K l n v) = 0
      rw [zc ei n]
      cases eb : Nat.beq w n with
      | false => rfl
      | true => rw [<- beq_eq _ _ eb, ei]; rfl

/-- At most as many sources below N as class-l edges. -/
theorem srcA_count (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N l : Nat) :
    cntB (fun u => srcA G bk K N l u) N <= ecl G bk K N l := by
  rw [cnt_sum]
  have h1 := sum_le _ _ (fun u => ib_srcA G bk K N l u) N
  have e1 : sumF (fun u => sumF (fun v => sumG (fun pg => ib (hit bk K l u v pg)) G) N) N =
      sumF (fun v => sumG (fun pg => sumF (fun u => ib (hit bk K l u v pg)) N) G) N := by
    rw [<- sum_swap (fun u v => sumG (fun pg => ib (hit bk K l u v pg)) G) N N]
    exact sum_congr N (fun v => sum_sumG (fun pg u => ib (hit bk K l u v pg)) N G)
  rw [e1] at h1
  exact Nat.le_trans h1 (sum_le _ _ (fun v => sumG_le _ _ G (fun pg _ => src_sum bk K l v N pg)) N)

theorem not_beq (a b : Nat) (h : (!(Nat.beq a b)) = true) : Not (a = b) := fun e => by
  rw [e, beq_self] at h; exact Bool.noConfusion h

/-- The step hypothesis for the light level. -/
theorem step_A (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N l : Nat) (hl : l < K)
    (hnest : forall u v, bk l u = bk l v -> bk (l + 1) u = bk (l + 1) v)
    (hmono : forall u v, u <= v -> bk (l + 1) u <= bk (l + 1) v)
    (pg : Nat -> Option Nat) (hpg : pg ∈ G) (u v : Nat) (he : pg v = some u) (huv : u < v) (hv : v < N)
    (hA : srcA G bk K N l u = false) :
    (bk l u = bk l v /\ bk (l + 1) u <= bk (l + 1) v) \/
      (Not (bk l u = bk l v) /\ bk (l + 1) u < bk (l + 1) v) := by
  have hc : isC bk K l u v = false := by
    cases ec : isC bk K l u v with
    | false => rfl
    | true =>
      have hh : hit bk K l u v pg = true := by
        show (match pg v with | none => false | some w => Nat.beq w u && isC bk K l u v) = true
        rw [he]
        show (Nat.beq u u && isC bk K l u v) = true
        rw [beq_self, ec]; rfl
      have k := exB_of (fun v => anyG (fun pg => hit bk K l u v pg) G) v (anyG_of (fun q => hit bk K l u v q) pg hh G hpg) N hv
      have k' : srcA G bk K N l u = true := k
      rw [hA] at k'; exact Bool.noConfusion k'
  have hlK : Nat.blt l K = true := blt_of l K hl
  cases es : Nat.beq (bk l u) (bk l v) with
  | true =>
    have e := beq_eq _ _ es
    exact Or.inl ⟨e, Nat.le_of_eq (hnest u v e)⟩
  | false =>
    have hsk : sepK bk K l u v = true := by
      show (Nat.blt l K && !(Nat.beq (bk l u) (bk l v))) = true
      rw [hlK, es]; rfl
    have hc' : (sepK bk K l u v && !(sepK bk K (l + 1) u v)) = false := hc
    rw [hsk] at hc'
    have hs1 : sepK bk K (l + 1) u v = true := by
      cases e1 : sepK bk K (l + 1) u v with
      | true => rfl
      | false => rw [e1] at hc'; exact Bool.noConfusion hc'
    have hne : Not (bk (l + 1) u = bk (l + 1) v) := not_beq _ _ (and_r _ _ hs1)
    refine Or.inr ⟨fun e => ?_, Found.Pnp1226.le_ne_lt _ _ (hmono u v (Nat.le_of_lt huv)) hne⟩
    rw [e, beq_self] at es; exact Bool.noConfusion es
where blt_of (a b : Nat) (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

end Found.Pnp1228
#print axioms Found.Pnp1228.anyG_true
#print axioms Found.Pnp1228.anyG_of
#print axioms Found.Pnp1228.le_sumF
#print axioms Found.Pnp1228.ib_hit
#print axioms Found.Pnp1228.ib_srcA
#print axioms Found.Pnp1228.src_sum
#print axioms Found.Pnp1228.srcA_count
#print axioms Found.Pnp1228.not_beq
#print axioms Found.Pnp1228.step_A
