/-
  lib/acc/AccW5Ab2.lean — T46 shared library, P vs NP cell 5' (round 1541, S5-d route P2b, step 2). Any depth: a
  circuit whose first layer has s AccG gates over the literals (weights w r, tables g r) and whose upper part is any
  function F of the first-layer outputs cannot compute orK k once k >= (4M)^s + 1. Each pair t gets the class
  cls r t (weight difference of its second variable mod M, and which of its two literals has weight 0) for every
  first-layer gate r; code s t packs the s classes in base 4M; pigeonhole (php_eq) gives two pairs i < j with the
  same code. The inputs xG i i (pair i full) and xG i j (no pair full) differ only at the second variables of
  pairs i and j, and every first-layer gate gets the same sum mod M (modcanc) and the same zero test (zimp).
  Reuses or_true_r (AccNechED). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Ab
namespace LibAccW5Ab2
set_option autoImplicit false
open LibMod (md dv md_lt md_unique beq_true beq_self)
open LibAccDep2Sep (gsum)
open LibAccW5Split (bI)
open LibAccPhpEq (php_eq)
open LibAccM2M3And (le_gsum)
open LibAccW5FmC (two_lt)
open LibAccW5Ab (orK S tv S_vars gsum_two modcanc orK_true orK_false twice_inj odd_ne_even)

def Pv (w : Nat → Nat) (t : Nat) : Nat := tv w (2 * t + 1) true
def Nv (w : Nat → Nat) (t : Nat) : Nat := tv w (2 * t + 1) false

def cls (M' : Nat) (w : Nat → Nat) (t : Nat) : Nat :=
  4 * md (M' + 1) (Pv w t + M' * Nv w t) + (2 * bI (Nat.beq (Pv w t) 0) + bI (Nat.beq (Nv w t) 0))

theorem rem_lt (b c : Bool) : 2 * bI b + bI c < 4 := by cases b <;> cases c <;> decide

theorem rem_inj (b c b' c' : Bool) (h : 2 * bI b + bI c = 2 * bI b' + bI c') : b = b' ∧ c = c' := by
  cases b <;> cases c <;> cases b' <;> cases c' <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

theorem cls_lt (M' : Nat) (w : Nat → Nat) (t : Nat) : cls M' w t < 4 * (M' + 1) := by
  unfold cls
  have h1 := md_lt (Nat.zero_lt_succ M') (Pv w t + M' * Nv w t)
  have h2 := rem_lt (Nat.beq (Pv w t) 0) (Nat.beq (Nv w t) 0)
  generalize md (M' + 1) (Pv w t + M' * Nv w t) = a at h1 ⊢
  generalize 2 * bI (Nat.beq (Pv w t) 0) + bI (Nat.beq (Nv w t) 0) = r at h2 ⊢
  match Nat.le.dest (Nat.le_of_lt_succ h1) with
  | ⟨c, hc⟩ =>
    rw [← hc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 (4 * a)) (Nat.le.intro (k := 4 * c) (by lib_nat))

theorem cls_dec (M' : Nat) (w : Nat → Nat) (t1 t2 : Nat) (h : cls M' w t1 = cls M' w t2) :
    md (M' + 1) (Pv w t1 + M' * Nv w t1) = md (M' + 1) (Pv w t2 + M' * Nv w t2) ∧
    Nat.beq (Pv w t1) 0 = Nat.beq (Pv w t2) 0 ∧ Nat.beq (Nv w t1) 0 = Nat.beq (Nv w t2) 0 := by
  unfold cls at h
  have u1 := md_unique (rem_lt (Nat.beq (Pv w t1) 0) (Nat.beq (Nv w t1) 0)) rfl (n := 4)
    (a := 4 * md (M' + 1) (Pv w t1 + M' * Nv w t1) + (2 * bI (Nat.beq (Pv w t1) 0) + bI (Nat.beq (Nv w t1) 0)))
  have u2 := md_unique (rem_lt (Nat.beq (Pv w t2) 0) (Nat.beq (Nv w t2) 0)) rfl (n := 4)
    (a := 4 * md (M' + 1) (Pv w t2 + M' * Nv w t2) + (2 * bI (Nat.beq (Pv w t2) 0) + bI (Nat.beq (Nv w t2) 0)))
  rw [h] at u1
  have r := rem_inj _ _ _ _ (u1.1.symm.trans u2.1)
  exact ⟨u1.2.symm.trans u2.2, r.1, r.2⟩

theorem le_eq {a b c : Nat} (e : a = b) (h : b ≤ c) : a ≤ c := e ▸ h

def code (M' : Nat) (w : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, t => cls M' (w s) t + 4 * (M' + 1) * code M' w s t

theorem code_lt (M' : Nat) (w : Nat → Nat → Nat) : ∀ s t, code M' w s t + 1 ≤ (4 * (M' + 1)) ^ s
  | 0, _ => Nat.le_refl 1
  | s + 1, t => by
    show cls M' (w s) t + 4 * (M' + 1) * code M' w s t + 1 ≤ (4 * (M' + 1)) ^ s * (4 * (M' + 1))
    have h1 := cls_lt M' (w s) t
    have h2 := code_lt M' w s t
    generalize cls M' (w s) t = a at h1 ⊢
    generalize code M' w s t = c at h2 ⊢
    generalize (4 * (M' + 1)) ^ s = P at h2 ⊢
    generalize 4 * (M' + 1) = B at h1 ⊢
    have e1 : a + B * c + 1 ≤ B * c + B := by
      have := Nat.add_le_add_left h1 (B * c)
      exact le_eq (by lib_nat) this
    exact Nat.le_trans e1 (Nat.le_trans (Nat.le_of_eq (by lib_nat : B * c + B = B * (c + 1)))
      (le_eq (by lib_nat : B * (c + 1) = (c + 1) * B) (Nat.mul_le_mul_right B h2)))

theorem code_eq (M' : Nat) (w : Nat → Nat → Nat) : ∀ s t1 t2, code M' w s t1 = code M' w s t2 →
    ∀ r, r < s → cls M' (w r) t1 = cls M' (w r) t2
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | s + 1, t1, t2, h, r, hr => by
    have u1 := md_unique (cls_lt M' (w s) t1) (by lib_nat : cls M' (w s) t1 + 4 * (M' + 1) * code M' w s t1
      = 4 * (M' + 1) * code M' w s t1 + cls M' (w s) t1)
    have u2 := md_unique (cls_lt M' (w s) t2) (by lib_nat : cls M' (w s) t2 + 4 * (M' + 1) * code M' w s t2
      = 4 * (M' + 1) * code M' w s t2 + cls M' (w s) t2)
    have h' : cls M' (w s) t1 + 4 * (M' + 1) * code M' w s t1 = cls M' (w s) t2 + 4 * (M' + 1) * code M' w s t2 := h
    rw [h'] at u1
    cases Nat.lt_or_ge r s with
    | inl hl => exact code_eq M' w s t1 t2 (u1.2.symm.trans u2.2) r hl
    | inr hg =>
      have e : r = s := Nat.le_antisymm (Nat.le_of_lt_succ hr) hg
      rw [e]
      exact u1.1.symm.trans u2.1

def xG (i j : Nat) (v : Nat) : Bool := Nat.beq v (2 * i) || Nat.beq v (2 * j + 1)

/-- the zero test of a sum carried over from one input to the other. -/
theorem zimp (X Y a b c d : Nat) (h : X + a + b = Y + c + d) (hX : X = 0) (hc : c ≤ X) (hd : d ≤ X)
    (hcb : c = 0 → b = 0) (hda : d = 0 → a = 0) : Y = 0 := by
  have c0 : c = 0 := Nat.eq_zero_of_le_zero (hX ▸ hc)
  have d0 : d = 0 := Nat.eq_zero_of_le_zero (hX ▸ hd)
  rw [hX, hda d0, hcb c0, c0, d0] at h
  exact h.symm

theorem beq_iff0 {a b : Nat} (h : Nat.beq a 0 = Nat.beq b 0) (ha : a = 0) : b = 0 := by
  rw [ha] at h
  exact beq_true h.symm

theorem zero_test (X Y a b c d : Nat) (h : X + a + b = Y + c + d) (hc : c ≤ X) (hd : d ≤ X) (ha : a ≤ Y)
    (hb : b ≤ Y) (hcb : Nat.beq c 0 = Nat.beq b 0) (hda : Nat.beq d 0 = Nat.beq a 0) :
    Nat.beq X 0 = Nat.beq Y 0 := by
  cases hX : Nat.beq X 0 <;> cases hY : Nat.beq Y 0
  · rfl
  · have y := zimp Y X c d a b h.symm (beq_true hY) ha hb (beq_iff0 hda.symm) (beq_iff0 hcb.symm)
    rw [y] at hX
    exact Bool.noConfusion hX
  · have y := zimp X Y a b c d h (beq_true hX) hc hd (beq_iff0 hcb) (beq_iff0 hda)
    rw [y] at hY
    exact Bool.noConfusion hY
  · rfl

/-- one first-layer gate gets the same sum mod M and the same zero test on xG i i and xG i j. -/
theorem gate_same (M' k : Nat) (w : Nat → Nat) (i j : Nat) (hij : i ≠ j) (hik : i < k) (hjk : j < k)
    (hc : cls M' w i = cls M' w j) :
    md (M' + 1) (S w k (xG i i)) = md (M' + 1) (S w k (xG i j)) ∧
    Nat.beq (S w k (xG i i)) 0 = Nat.beq (S w k (xG i j)) 0 := by
  have hpq : 2 * i + 1 ≠ 2 * j + 1 := fun e => hij (twice_inj i j (Nat.succ.inj e))
  have hFG : ∀ v, v ≠ 2 * i + 1 → v ≠ 2 * j + 1 → tv w v (xG i i v) = tv w v (xG i j v) := fun v h1 h2 => by
    unfold xG
    rw [LibAccSubXor.bne v (2 * i + 1) h1, LibAccSubXor.bne v (2 * j + 1) h2]
  have hpA : xG i i (2 * i + 1) = true := by unfold xG; rw [beq_self]; exact LibAccNechED.or_true_r _
  have hpB : xG i j (2 * i + 1) = false := by
    unfold xG
    rw [LibAccSubXor.bne (2 * i + 1) (2 * i) (fun e => odd_ne_even i i e), LibAccSubXor.bne (2 * i + 1) (2 * j + 1) hpq]
    rfl
  have hqA : xG i i (2 * j + 1) = false := by
    unfold xG
    rw [LibAccSubXor.bne (2 * j + 1) (2 * i) (fun e => odd_ne_even j i e),
      LibAccSubXor.bne (2 * j + 1) (2 * i + 1) (fun e => hpq e.symm)]
    rfl
  have hqB : xG i j (2 * j + 1) = true := by unfold xG; rw [beq_self]; exact LibAccNechED.or_true_r _
  have hp := two_lt i k hik
  have hq := two_lt j k hjk
  have eq := gsum_two (fun v => tv w v (xG i i v)) (fun v => tv w v (xG i j v)) (2 * i + 1) (2 * j + 1)
    hpq hFG (2 * k) hp hq
  rw [hpA, hpB, hqA, hqB] at eq
  have lA1 := le_gsum (fun v => tv w v (xG i i v)) (2 * k) (2 * i + 1) hp
  have lA2 := le_gsum (fun v => tv w v (xG i i v)) (2 * k) (2 * j + 1) hq
  have lB1 := le_gsum (fun v => tv w v (xG i j v)) (2 * k) (2 * i + 1) hp
  have lB2 := le_gsum (fun v => tv w v (xG i j v)) (2 * k) (2 * j + 1) hq
  rw [hpA] at lA1
  rw [hqA] at lA2
  rw [hpB] at lB1
  rw [hqB] at lB2
  have d := cls_dec M' w i j hc
  rw [S_vars, S_vars]
  exact ⟨modcanc M' _ _ _ _ _ _ eq d.1,
    zero_test _ _ _ _ _ _ eq lA1 lA2 lB1 lB2 d.2.1 d.2.2.symm⟩

/-- **first_layer_fail**: any circuit whose first layer has s AccG (M'+1) gates over the literals fails on orK k
  when k >= (4 (M'+1))^s + 1; F is the rest of the circuit, a function of the first-layer outputs. -/
theorem first_layer_fail (M' s k : Nat) (hk : (4 * (M' + 1)) ^ s + 1 ≤ k) (w : Nat → Nat → Nat)
    (g : Nat → Nat → Bool → Bool) (F : (Nat → Bool) → Bool)
    (hF : ∀ a b : Nat → Bool, (∀ r, r < s → a r = b r) → F a = F b) :
    ∃ x : Nat → Bool, F (fun r => g r (md (M' + 1) (S (w r) k x)) (Nat.beq (S (w r) k x) 0)) ≠ orK x k :=
  match php_eq ((4 * (M' + 1)) ^ s) (code M' w s) (fun t _ => code_lt M' w s t) with
  | ⟨i, j, hij, hj, hc⟩ =>
    have hjk : j < k := Nat.lt_of_le_of_lt hj hk
    have hik : i < k := Nat.lt_trans hij hjk
    have hsame : F (fun r => g r (md (M' + 1) (S (w r) k (xG i i))) (Nat.beq (S (w r) k (xG i i)) 0))
        = F (fun r => g r (md (M' + 1) (S (w r) k (xG i j))) (Nat.beq (S (w r) k (xG i j)) 0)) :=
      hF _ _ (fun r hr => by
        have gs := gate_same M' k (w r) i j (Nat.ne_of_lt hij) hik hjk (code_eq M' w s i j hc r hr)
        show g r (md (M' + 1) (S (w r) k (xG i i))) (Nat.beq (S (w r) k (xG i i)) 0)
          = g r (md (M' + 1) (S (w r) k (xG i j))) (Nat.beq (S (w r) k (xG i j)) 0)
        rw [gs.1, gs.2])
    have oA : orK (xG i i) k = true := orK_true _ i (by
      unfold xG
      rw [beq_self (2 * i), beq_self (2 * i + 1), LibAccNechED.or_true_r]
      rfl) k hik
    have oB : orK (xG i j) k = false := orK_false _ k (fun m _ => by
      unfold xG
      rw [LibAccSubXor.bne (2 * m) (2 * j + 1) (fun e => odd_ne_even j m e.symm),
        LibAccSubXor.bne (2 * m + 1) (2 * i) (fun e => odd_ne_even m i e)]
      cases e1 : Nat.beq (2 * m) (2 * i) <;> cases e2 : Nat.beq (2 * m + 1) (2 * j + 1)
      · rfl
      · rfl
      · rfl
      · exact absurd ((twice_inj m i (beq_true e1)).symm.trans (twice_inj m j (Nat.succ.inj (beq_true e2))))
          (Nat.ne_of_lt hij))
    by
      cases hv : F (fun r => g r (md (M' + 1) (S (w r) k (xG i i))) (Nat.beq (S (w r) k (xG i i)) 0))
      · exact ⟨xG i i, by rw [hv, oA]; exact Bool.noConfusion⟩
      · exact ⟨xG i j, by rw [← hsame, hv, oB]; exact Bool.noConfusion⟩

end LibAccW5Ab2

#print axioms LibAccW5Ab2.rem_lt
#print axioms LibAccW5Ab2.rem_inj
#print axioms LibAccW5Ab2.cls_lt
#print axioms LibAccW5Ab2.cls_dec
#print axioms LibAccW5Ab2.le_eq
#print axioms LibAccW5Ab2.code_lt
#print axioms LibAccW5Ab2.code_eq
#print axioms LibAccW5Ab2.zimp
#print axioms LibAccW5Ab2.beq_iff0
#print axioms LibAccW5Ab2.zero_test
#print axioms LibAccW5Ab2.gate_same
#print axioms LibAccW5Ab2.first_layer_fail
