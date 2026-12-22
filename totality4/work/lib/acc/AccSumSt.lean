import lib.acc.AccGrowth
/-
  lib/acc/AccSumSt.lean — T46 shared library, P vs NP cell 5' (round 351, wall W58: linear D5, piece G2a).
  States of Z_6^s × Z_5 as (List Nat, Nat). The translation by g = (v, 1), tau v (x, z) = (x + v mod 6, z + 1 mod 5),
  is made injective on all of List Nat × Nat by rot m b a = (a + b mod m if a < m, else a) (rot_inj, tau_inj).
  For valid states (entries < 6, z < 5) the 6-th iterate has the same vector part and a different Z_5 part
  (it_tau, it6_fst, it6_snd), so in a list on which the projection to the vector part is injective every run along
  tau has length ≤ 6 (run6): the run hypothesis of AccGrowth.grow with o = 6.
    rot, mcancel, rot_inj, hdN, tlN, addR, addR_inj, tau, tau_inj, AllLt, addK, rot_md, addR_addK, addK_zero, it_tau,
    addK_six, it6_fst, it6_snd, ex_false, PInj, run6
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSumSt
open LibMod
open LibAccGrowth (memE memE_mem it)

/-- a + b mod m on [0, m), identity elsewhere. -/
def rot (m b a : Nat) : Nat := cond (Nat.ble (a + 1) m) (md m (a + b)) a

theorem mcancel (k b a a' : Nat) (ha : a < k + 1) (ha' : a' < k + 1) (e : md (k + 1) (a + b) = md (k + 1) (a' + b)) :
    a = a' := by
  have h1 : md (k + 1) (a + b + k * b) = md (k + 1) (a' + b + k * b) := by
    rw [md_add (Nat.succ_pos k) (a + b), md_add (Nat.succ_pos k) (a' + b), e]
  rw [show a + b + k * b = a + (k + 1) * b by lib_nat, show a' + b + k * b = a' + (k + 1) * b by lib_nat,
    md_add_mul (Nat.succ_pos k), md_add_mul (Nat.succ_pos k), md_of_lt (Nat.succ_pos k) ha, md_of_lt (Nat.succ_pos k) ha'] at h1
  exact h1

theorem ble_f (a m : Nat) (h : Nat.ble (a + 1) m = false) : m ≤ a := by
  match Nat.lt_or_ge a m with
  | .inl l => rw [Nat.ble_eq_true_of_le l] at h; exact absurd h (by decide)
  | .inr l => exact l

theorem rot_inj (k b : Nat) (a a' : Nat) (e : rot (k + 1) b a = rot (k + 1) b a') : a = a' := by
  revert e
  unfold rot
  cases h : Nat.ble (a + 1) (k + 1) <;> cases h' : Nat.ble (a' + 1) (k + 1) <;> intro e
  · exact e
  · have l1 := ble_f a (k + 1) h
    have l2 := md_lt (Nat.succ_pos k) (a' + b)
    have e' : a = md (k + 1) (a' + b) := e
    rw [← e'] at l2; exact absurd (Nat.lt_of_lt_of_le l2 l1) (Nat.lt_irrefl _)
  · have l1 := ble_f a' (k + 1) h'
    have l2 := md_lt (Nat.succ_pos k) (a + b)
    have e' : md (k + 1) (a + b) = a' := e
    rw [e'] at l2; exact absurd (Nat.lt_of_lt_of_le l2 l1) (Nat.lt_irrefl _)
  · exact mcancel k b a a' (Nat.le_of_ble_eq_true h) (Nat.le_of_ble_eq_true h') e

def hdN : List Nat → Nat
  | [] => 0
  | b :: _ => b

def tlN : List Nat → List Nat
  | [] => []
  | _ :: v => v

/-- entrywise x + v mod 6 (as rot). -/
def addR : List Nat → List Nat → List Nat
  | _, [] => []
  | v, a :: x => rot 6 (hdN v) a :: addR (tlN v) x

theorem addR_inj : ∀ (v x y : List Nat), addR v x = addR v y → x = y
  | _, [], [], _ => rfl
  | _, [], _ :: _, e => nomatch e
  | _, _ :: _, [], e => nomatch e
  | v, a :: x, a' :: y, e => by
    have e1 := List.cons.inj e
    rw [rot_inj 5 (hdN v) a a' e1.1, addR_inj (tlN v) x y e1.2]

abbrev St := Prod (List Nat) Nat

/-- translation by (v, 1). -/
def tau (v : List Nat) (q : St) : St := (addR v q.1, rot 5 1 q.2)

theorem tau_inj (v : List Nat) : ∀ (q q' : St), tau v q = tau v q' → q = q'
  | (x, z), (x', z'), e => by
    have e1 := Prod.mk.inj e
    have a : x = x' := addR_inj v x x' e1.1
    have b : z = z' := rot_inj 4 1 z z' e1.2
    rw [a, b]

/-- all entries < m. -/
def AllLt (m : Nat) : List Nat → Prop
  | [] => True
  | a :: x => a < m ∧ AllLt m x

/-- entrywise a + k · v_i mod 6. -/
def addK (k : Nat) : List Nat → List Nat → List Nat
  | _, [] => []
  | v, a :: x => md 6 (a + k * hdN v) :: addK k (tlN v) x

theorem rot_md (k b c : Nat) : rot (k + 1) b (md (k + 1) c) = md (k + 1) (c + b) := by
  unfold rot
  rw [Nat.ble_eq_true_of_le (md_lt (Nat.succ_pos k) c)]
  show md (k + 1) (md (k + 1) c + b) = _
  rw [md_add_l (Nat.succ_pos k)]

theorem addR_addK (k : Nat) : ∀ (v x : List Nat), addR v (addK k v x) = addK (k + 1) v x
  | _, [] => rfl
  | v, a :: x => by
    show rot 6 (hdN v) (md 6 (a + k * hdN v)) :: addR (tlN v) (addK k (tlN v) x)
      = md 6 (a + (k + 1) * hdN v) :: addK (k + 1) (tlN v) x
    rw [rot_md 5, addR_addK k (tlN v) x, show a + k * hdN v + hdN v = a + (k + 1) * hdN v by lib_nat]

theorem addK_zero : ∀ (v x : List Nat), AllLt 6 x → addK 0 v x = x
  | _, [], _ => rfl
  | v, a :: x, h => by
    show md 6 (a + 0 * hdN v) :: addK 0 (tlN v) x = a :: x
    rw [Nat.zero_mul, Nat.add_zero, md_of_lt (by decide : 0 < 6) h.1, addK_zero (tlN v) x h.2]

/-- **Iterates of tau on a valid state.** -/
theorem it_tau (v x : List Nat) (z : Nat) (hx : AllLt 6 x) (hz : z < 5) : ∀ k,
    it (tau v) k (x, z) = (addK k v x, md 5 (z + k))
  | 0 => by
    show (x, z) = (addK 0 v x, md 5 (z + 0))
    rw [addK_zero v x hx, Nat.add_zero, md_of_lt (by decide : 0 < 5) hz]
  | k + 1 => by
    show tau v (it (tau v) k (x, z)) = _
    rw [it_tau v x z hx hz k]
    show (addR v (addK k v x), rot 5 1 (md 5 (z + k))) = _
    rw [addR_addK, rot_md 4]
    rfl

theorem addK_six : ∀ (v x : List Nat), AllLt 6 x → addK 6 v x = x
  | _, [], _ => rfl
  | v, a :: x, h => by
    show md 6 (a + 6 * hdN v) :: addK 6 (tlN v) x = a :: x
    rw [md_add_mul (by decide : 0 < 6), md_of_lt (by decide : 0 < 6) h.1, addK_six (tlN v) x h.2]

theorem it6_fst (v x : List Nat) (z : Nat) (hx : AllLt 6 x) (hz : z < 5) : (it (tau v) 6 (x, z)).1 = x := by
  rw [it_tau v x z hx hz 6]
  exact addK_six v x hx

theorem it6_snd (v x : List Nat) (z : Nat) (hx : AllLt 6 x) (hz : z < 5) : (it (tau v) 6 (x, z)).2 ≠ z := by
  rw [it_tau v x z hx hz 6]
  show md 5 (z + 6) ≠ z
  match z, hz with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | k + 5, h => exact absurd h (fun q => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from q)))

theorem ex_false (q : Nat → Bool) : ∀ n, (∀ k, k < n → q k = true) ∨ ∃ k, k < n ∧ q k = false
  | 0 => .inl (fun k h => absurd h (Nat.not_lt_zero k))
  | n + 1 => by
    cases ex_false q n with
    | inr h => match h with | ⟨k, hk, hq⟩ => exact .inr ⟨k, Nat.lt_succ_of_lt hk, hq⟩
    | inl h =>
      cases e : q n
      · exact .inr ⟨n, Nat.lt_succ_self n, e⟩
      · exact .inl (fun k hk => match Nat.lt_or_ge k n with
          | .inl l => h k l
          | .inr l => by rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) l]; exact e)

/-- the projection to the vector part is injective on l. -/
def PInj (l : List St) : Prop := ∀ a b, a ∈ l → b ∈ l → a.1 = b.1 → a = b

/-- **Runs along tau have length ≤ 6 in a projection-injective list of valid states.** -/
theorem run6 (v : List Nat) (l : List St) (hp : PInj l) (hv : ∀ a, a ∈ l → AllLt 6 a.1 ∧ a.2 < 5) :
    ∀ a, a ∈ l → ∃ k, k < 6 ∧ memE (it (tau v) (k + 1) a) l = false := by
  intro a ha
  cases ex_false (fun k => memE (it (tau v) (k + 1) a) l) 6 with
  | inr h => exact h
  | inl h =>
    exfalso
    have m6 : it (tau v) 6 a ∈ l := memE_mem _ l (h 5 (by decide))
    have va := hv a ha
    revert m6 va
    cases a with
    | mk x z =>
      intro m6 va
      have e := hp _ _ m6 ha (it6_fst v x z va.1 va.2)
      exact it6_snd v x z va.1 va.2 (congrArg Prod.snd e)

end LibAccSumSt

#print axioms LibAccSumSt.mcancel
#print axioms LibAccSumSt.ble_f
#print axioms LibAccSumSt.rot_inj
#print axioms LibAccSumSt.addR_inj
#print axioms LibAccSumSt.tau_inj
#print axioms LibAccSumSt.rot_md
#print axioms LibAccSumSt.addR_addK
#print axioms LibAccSumSt.addK_zero
#print axioms LibAccSumSt.it_tau
#print axioms LibAccSumSt.addK_six
#print axioms LibAccSumSt.it6_fst
#print axioms LibAccSumSt.it6_snd
#print axioms LibAccSumSt.ex_false
#print axioms LibAccSumSt.run6
