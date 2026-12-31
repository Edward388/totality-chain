/-
  lib/acc/AccSigFiber.lean — T46 shared library, P vs NP cell 5' (round 833). **Fibers of the signature code.** For a
  MOD_2-of-MOD_6 circuit with weights in {0, 1, 2, 4, 5} (zero on gates g >= r) computing the second count bit, and an
  input x below n with signature Sx = gates giving x a nonzero weight (m = |Sx|): positions y != x below n with the same
  code of their zero/nonzero pattern on Sx number at most 4 + 2 * 6^m (fiber_bound). Two positions of one fiber lie in
  every gate containing x and the other; AccB2PairCapM.b2_pair_capM with columns = base-6 codes of the weights on Sx
  and q_bound give the bound. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateList
namespace LibAccSigFiber
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccZsList (len lsum app)
open LibAccTripSplit (ic filt filt_all lsum_filt)
open LibAccNatListCnt (cnt allG allG_get)
open LibAccB2PairCap (cp inU allG_of)
open LibAccB2PairCapM (b2_pair_capM q_bound)
open LibAccGateList (upto upto_mem mem_upto codeL codeL_lt codeL_inj)

def sig (a : Nat → Nat → Nat) (r x : Nat) : List Nat := upto (fun g => !Nat.beq (a g x) 0) r
def tcode (a : Nat → Nat → Nat) (r x y : Nat) : Nat := codeL 2 (fun g => cond (Nat.beq (a g y) 0) 0 1) (sig a r x)
def wcode (a : Nat → Nat → Nat) (r x e : Nat) : Nat := codeL 6 (fun g => a g e) (sig a r x)

theorem filt_sub (p : Nat → Bool) {e : Nat} : ∀ l : List Nat, e ∈ filt p l → e ∈ l
  | [], h => by cases h
  | x :: l, h => by
    have h' : e ∈ cond (p x) (x :: filt p l) (filt p l) := h
    cases hp : p x
    · rw [hp] at h'; exact List.Mem.tail _ (filt_sub p l h')
    · rw [hp] at h'
      cases h' with
      | head => exact List.Mem.head _
      | tail _ h'' => exact List.Mem.tail _ (filt_sub p l h'')

theorem cnt_filt_le (p : Nat → Bool) (q : Nat) (l : List Nat) : cnt q (filt p l) ≤ cnt q l := by
  show lsum _ 0 (filt p l) ≤ lsum _ 0 l
  rw [lsum_filt p _ 0 l]; exact Nat.le_add_right _ _

theorem ind_lt2 (a : Nat → Nat → Nat) (y g : Nat) : cond (Nat.beq (a g y) 0) 0 1 < 2 := by
  cases Nat.beq (a g y) 0
  · exact Nat.lt_succ_self 1
  · exact Nat.succ_pos 1

theorem w_lt6 (a : Nat → Nat → Nat) (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (g e : Nat) :
    a g e < 6 := by
  rcases hw g e with q | q | q | q | q <;> rw [q] <;> exact Nat.le_of_ble_eq_true rfl

/-- **Fiber bound for the signature code.** -/
theorem fiber_bound (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (x : Nat) (hx : x < n) (Ys : List Nat) (hYs : ∀ y, y ∈ Ys → y < n ∧ y ≠ x) (hnd : ∀ q, cnt q (x :: Ys) ≤ 1)
    (v : Nat) : len (filt (fun y => Nat.beq (tcode a r x y) v) Ys) ≤ 4 + 2 * 6 ^ len (sig a r x) := by
  cases hF : filt (fun y => Nat.beq (tcode a r x y) v) Ys with
  | nil => exact Nat.zero_le _
  | cons y0 rest =>
    have inF : ∀ e, e ∈ y0 :: rest → e ∈ Ys ∧ tcode a r x e = v := fun e he => by
      rw [← hF] at he
      exact ⟨filt_sub _ Ys he, LibMod.beq_true (filt_all _ Ys e he)⟩
    have hy0 := inF y0 (List.Mem.head _)
    have hy0n := hYs y0 hy0.1
    -- gates containing the pair lie in the signature of x
    have insig : ∀ g, cp a x y0 g = true → g ∈ sig a r x ∧ Nat.beq (a g y0) 0 = false := fun g hc => by
      have hx0 := LibAccB2PairCap.nz_pair_i a x y0 g hc
      have hy00 := LibAccB2PairCap.nz_pair_j a x y0 g hc
      match Nat.lt_or_ge g r with
      | Or.inl hg =>
        exact ⟨mem_upto _ r g (by show (!Nat.beq (a g x) 0) = true; rw [hx0]; rfl) hg, hy00⟩
      | Or.inr hg => rw [ha0 g x hg] at hx0; exact Bool.noConfusion hx0
    have hlU : ∀ e, e ∈ rest → inU a x y0 n r e = true := fun e he => by
      have he' := inF e (List.Mem.tail _ he)
      have hen := (hYs e he'.1).1
      show (Nat.blt e n && allG _ _) = true
      have hb : Nat.blt e n = true := Nat.ble_eq_true_of_le hen
      rw [hb, allG_of _ r (fun g _ => ?_)]; rfl
      cases hc : cp a x y0 g
      · rfl
      · obtain ⟨hgs, hy00⟩ := insig g hc
        have eq := codeL_inj 2 _ _ (sig a r x) (fun g _ => ind_lt2 a e g) (fun g _ => ind_lt2 a y0 g)
          (he'.2.trans hy0.2.symm) g hgs
        revert eq
        show cond (Nat.beq (a g e) 0) 0 1 = cond (Nat.beq (a g y0) 0) 0 1 → (!true || !Nat.beq (a g e) 0) = true
        rw [hy00]
        cases Nat.beq (a g e) 0
        · intro _; rfl
        · intro q; exact Nat.noConfusion q
    have hcolA : ∀ e e', wcode a r x e = wcode a r x e' → ∀ g, cp a x y0 g = true → a g e = a g e' :=
      fun e e' he g hc => codeL_inj 6 _ _ (sig a r x) (fun g _ => w_lt6 a hw g e) (fun g _ => w_lt6 a hw g e') he g
        (insig g hc).1
    have hpl : ∀ q, cnt q (app [x, y0] rest) ≤ 1 := fun q => by
      show cond (Nat.beq x q) 1 0 + cnt q (y0 :: rest) ≤ 1
      have a1 := cnt_filt_le (fun y => Nat.beq (tcode a r x y) v) q Ys
      rw [hF] at a1
      exact Nat.le_trans (Nat.add_le_add_left a1 _) (hnd q)
    obtain ⟨bs, Q, hQ, hlen, hbs⟩ := b2_pair_capM n r h a hw hC x y0 (fun e => hy0n.2 e.symm) hx hy0n.1
      (wcode a r x) hcolA rest hlU hpl
    have hQb := q_bound (wcode a r x) (6 ^ len (sig a r x)) Q
      (fun e _ => codeL_lt 6 _ (sig a r x) (fun g _ => w_lt6 a hw g e)) hQ
    show len rest + 1 ≤ 4 + 2 * 6 ^ len (sig a r x)
    rw [hlen]
    have e3 : 3 * len bs ≤ 3 := by
      have := Nat.mul_le_mul_left 3 hbs; exact this
    have : 3 * len bs + len Q + 1 ≤ 3 + 2 * 6 ^ len (sig a r x) + 1 := Nat.add_le_add_right (Nat.add_le_add e3 hQb) 1
    exact Nat.le_trans this (by
      generalize 2 * 6 ^ len (sig a r x) = t
      show 3 + t + 1 ≤ 4 + t
      rw [Nat.add_right_comm]; exact Nat.le_refl _)

end LibAccSigFiber

#print axioms LibAccSigFiber.sig
#print axioms LibAccSigFiber.tcode
#print axioms LibAccSigFiber.wcode
#print axioms LibAccSigFiber.filt_sub
#print axioms LibAccSigFiber.cnt_filt_le
#print axioms LibAccSigFiber.ind_lt2
#print axioms LibAccSigFiber.w_lt6
#print axioms LibAccSigFiber.fiber_bound
