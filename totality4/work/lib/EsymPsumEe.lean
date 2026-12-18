/-
  lib/EsymPsumEe.lean — T46 shared library: power sums determine the elementary symmetric sums when
  1, 2, 3, ... are invertible (Newton's identities, lib/Newton.newton_field):
    qs_sh        the Newton weights qs l are a shift: cv (qs l) g (k+1) = cv (qs' l) g k
    le_split     j ≤ k + 1  ⇒  j ≤ k  or  j = k + 1        (via Nat.le.dest, no `cases` on ≤)
    esym_of_psum p_i(l) = p_i(l') for all i  ⇒  e_k(l) = e_k(l') for all k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceDet

namespace LibEsymPsumEe
open DetChain LibRing LibNewton

section
variable {V : Type} (K : CRing V)

def qs' (l : List V) (i : Nat) : V := K.mul (sg K i) (psum K l (i + 1))

theorem qs_sh (l : List V) (g : Nat → V) (k : Nat) : cv K (qs K l) g (k + 1) = cv K (qs' K l) g k := by
  rw [← cv_sh_l K (qs' K l) g k]
  exact cv_ext K (k + 1) _ _ _ _ (fun i => match i with | 0 => rfl | _ + 1 => rfl) (fun _ => rfl)

theorem e0 : ∀ l : List V, esym K l 0 = K.one
  | [] => rfl
  | _ :: _ => rfl

theorem le_split {j k : Nat} (h : j ≤ k + 1) : j ≤ k ∨ j = k + 1 :=
  match Nat.le.dest h with
  | ⟨0, hn⟩ => Or.inr hn
  | ⟨n + 1, hn⟩ => Or.inl (Nat.le.intro (Nat.succ.inj hn : j + n = k))

theorem le_zero_eq {j : Nat} (h : j ≤ 0) : j = 0 :=
  match j, Nat.le.dest h with
  | 0, _ => rfl
  | j + 1, ⟨n, hn⟩ => absurd (show j + n + 1 = 0 from by rw [← hn]; lib_nat) (fun e => Nat.noConfusion e)

/-- **Equal power sums give equal elementary symmetric sums (when 1, 2, 3, ... are invertible).** -/
theorem esym_of_psum (l l' : List V) (hinv : ∀ k : Nat, ∃ u : V, K.mul (castN K (k + 1)) u = K.one)
    (hp : ∀ i, psum K l i = psum K l' i) : ∀ k, esym K l k = esym K l' k := by
  have main : ∀ k j, j ≤ k → esym K l j = esym K l' j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [le_zero_eq hj, e0, e0]
    | succ k ih =>
      intro j hj
      cases le_split hj with
      | inl h => exact ih j h
      | inr h =>
        rw [h]
        match hinv k with
        | ⟨u, hu⟩ =>
          rw [newton_field K l (k + 1) u hu, newton_field K l' (k + 1) u hu, qs_sh, qs_sh,
            LibTraceDet.cv_congr_le K k _ (qs' K l') _ (esym K l')
              (fun i _ => by show K.mul _ (psum K l (i + 1)) = K.mul _ (psum K l' (i + 1)); rw [hp]) ih]
  exact fun k => main k k (Nat.le_refl k)
end

end LibEsymPsumEe

#print axioms LibEsymPsumEe.qs_sh
#print axioms LibEsymPsumEe.e0
#print axioms LibEsymPsumEe.le_split
#print axioms LibEsymPsumEe.le_zero_eq
#print axioms LibEsymPsumEe.esym_of_psum
