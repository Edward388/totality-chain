/-
  lib/FixCount.lean — T46 shared library (G1615): in finite-field data of size p^D with n ∣ D, exactly p^n elements
  satisfy x^(p^n) = x.

    dec_eq         P ↔ Q (as two implications) ⇒ decide P = decide Q
    len_filt_eq    predicates agreeing on l have filters of the same length
    len_filt_succ  they agree off z ∈ l (duplicate-free), p z = true, p' z = false ⇒ |filt p l| = |filt p' l| + 1
    fix_count      |{x : x^(p^n) = x}| = p^n      (0 together with the (p^n − 1)-th roots of unity, LibRootsCount)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FDBridge
import lib.RootsCount
import lib.ResSymInt

namespace LibFixCount
open DetChain LibRing LibDist LibKumUnits LibKumTower LibKumTowerList

theorem dec_eq {P Q : Prop} [dP : Decidable P] [dQ : Decidable Q] (h1 : P → Q) (h2 : Q → P) : decide P = decide Q := by
  cases dP with
  | isTrue hp =>
    cases dQ with
    | isTrue _ => rfl
    | isFalse hq => exact absurd (h1 hp) hq
  | isFalse hp =>
    cases dQ with
    | isTrue hq => exact absurd (h2 hq) hp
    | isFalse _ => rfl

section Lists
variable {A : Type}

theorem len_filt_eq (p p' : A → Bool) : ∀ l : List A, (∀ x, x ∈ l → p x = p' x) → (filt p l).length = (filt p' l).length
  | [], _ => rfl
  | a :: l, h => by
    have ih := len_filt_eq p p' l (fun x hx => h x (List.Mem.tail a hx))
    unfold filt; rw [h a (List.Mem.head l)]
    cases p' a with
    | false => exact ih
    | true => exact congrArg (· + 1) ih

theorem len_filt_succ (d : DecidableEq A) (z : A) (p p' : A → Bool) (hz : p z = true) (hz' : p' z = false)
    (hne : ∀ x, x ≠ z → p x = p' x) : ∀ l : List A, LibPoly.Dist l → z ∈ l → (filt p l).length = (filt p' l).length + 1
  | [], _, h => nomatch h
  | a :: l, hd, hm => by
    cases d a z with
    | isTrue he =>
      rw [he] at hd ⊢
      have e := len_filt_eq p p' l (fun x hx => hne x (hd.1 x hx))
      show (cond (p z) (z :: filt p l) (filt p l)).length = (cond (p' z) (z :: filt p' l) (filt p' l)).length + 1
      rw [hz, hz']; exact congrArg (· + 1) e
    | isFalse hn =>
      have hl : z ∈ l := by
        cases hm with
        | head => exact absurd rfl hn
        | tail _ h => exact h
      have ih := len_filt_succ d z p p' hz hz' hne l hd.2 hl
      show (cond (p a) (a :: filt p l) (filt p l)).length = (cond (p' a) (a :: filt p' l) (filt p' l)).length + 1
      rw [hne a hn]
      cases p' a with
      | false => exact ih
      | true => exact congrArg (· + 1) ih

end Lists

/-- **Exactly p^n fixed points.** -/
theorem fix_count {R : Type} (F : FFData R) (n D k : Nat) (hn : 1 ≤ n) (hD : usz F + 1 = (F.p1 + 1) ^ D) (hDk : D = n * k) :
    (filt (fun x => @decide (pw F.K x ((F.p1 + 1) ^ n) = x) (F.dec _ _)) F.els).length = (F.p1 + 1) ^ n := by
  letI : DecidableEq R := F.dec
  have hN : 1 ≤ F.p1 := by
    cases h : F.p1 with
    | zero =>
      have hc := F.hch
      rw [h] at hc
      exact absurd (show F.K.one = F.K.zero by rw [show F.K.one = F.K.add F.K.one F.K.zero by lib_ring]; exact hc) F.one_ne
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  obtain ⟨n1, hn1⟩ := LibASStep.ex_succ n hn
  have hQ2 : 2 ≤ (F.p1 + 1) ^ n := by rw [hn1]; exact LibASTrace.two_le_pow F.p1 hN n1
  obtain ⟨e', he'⟩ := LibASStep.ex_two _ hQ2
  -- |U| = (e' + 1)·M
  obtain ⟨M, hM⟩ := LibKumStepNat.step_mul ((F.p1 + 1) ^ n) (e' + 1) 1 1
    (by rw [show ((F.p1 + 1) ^ n) ^ 1 = (F.p1 + 1) ^ n from Nat.one_mul _, he']; lib_nat) k
  have hU : usz F = (e' + 1) * M := by
    apply Nat.succ.inj; show usz F + 1 = (e' + 1) * M + 1
    rw [hD, hDk, ← LibKumTower.pow_pow, ← hM, Nat.one_mul]
  have hM1 : 1 ≤ M := by
    cases M with
    | zero =>
      have h1 : F.K.one ∈ erase F.dec F.K.zero F.els := mem_erase F.dec F.K.zero F.one_ne (F.comp _)
      have hl : (erase F.dec F.K.zero F.els).length = 0 := hU
      cases hE : erase F.dec F.K.zero F.els with
      | nil => rw [hE] at h1; exact absurd h1 List.not_mem_nil
      | cons _ _ => rw [hE] at hl; exact Nat.noConfusion hl
    | succ M => exact Nat.succ_le_succ (Nat.zero_le M)
  obtain ⟨d', hd'⟩ := LibASStep.ex_succ M hM1
  obtain ⟨n', hn'⟩ := LibASStep.ex_succ (usz F) (by rw [hU, hd']; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d')))
  have hrc := LibRootsCount.roots_count F.K F.nozd F.one_ne F.els F.dist F.comp n'
    (LibFDBridge.els_len F n' hn') (LibFDBridge.fer_n F n' hn') d' e' (by rw [← hn', hU, hd', Nat.mul_comm])
  rw [he']
  rw [len_filt_succ F.dec F.K.zero _ (fun x => decide (pw F.K x (e' + 1) = F.K.one))
      (by
        show decide (pw F.K F.K.zero (e' + 2) = F.K.zero) = true
        exact decide_eq_true (LibFrobCastZ.pw_zero_succ F.K (e' + 1)))
      (by
        show decide (pw F.K F.K.zero (e' + 1) = F.K.one) = false
        exact decide_eq_false (fun h => F.one_ne (h.symm.trans (LibFrobCastZ.pw_zero_succ F.K e'))))
      (fun x hx => dec_eq
        (fun h => LibResSymInt.prime_fer F.K F.nozd (e' + 1) x hx h)
        (fun h => by show F.K.mul (pw F.K x (e' + 1)) x = x; rw [h]; exact F.K.one_mul x))
      F.els F.dist (F.comp _), hrc]

end LibFixCount

#print axioms LibFixCount.dec_eq
#print axioms LibFixCount.len_filt_succ
#print axioms LibFixCount.fix_count

#print axioms LibFixCount.len_filt_eq
