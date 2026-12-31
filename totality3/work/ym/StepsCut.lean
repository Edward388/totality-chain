/-
  ym/StepsCut — T45, CL1-b3 (Band0, region of BandP, step 47m-10z): the inequality of the exponents is needed at the first n + 1 steps only.
  ExpSwap.Ie asks for all times t, but the classical solution of ym/QuadStart is of use up to the time T = n + 1 and grows after it.
    ct       a family of times cut at T: its members up to T, a fixed one after T
    ct_a, ct_b, ct_p   the members, and a property of all of them
    ie       **from the inequality at the steps t ≤ n the full ExpSwap.Ie for the cut families**: no shift after T, k_t = M after n
    pc_c     the product of the constants of the first n + 1 steps does not see the cut
  Rational numbers for ie.  Lean 4 core only, no axioms.
-/
import ym.StartSwap
import ym.ExpSwap

namespace StepsCut

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open ExpSwap (Bd Ie)

section
variable {X : Type} (d : X)

/-- cut at T -/
def ct : Nat → (Nat → X) → Nat → X
  | 0, f, 0 => f 0
  | 0, _, _ + 1 => d
  | _ + 1, f, 0 => f 0
  | T + 1, f, t + 1 => ct T (fun i => f (i + 1)) t

theorem ct_0 (T : Nat) (f : Nat → X) : ct d T f 0 = f 0 := by
  cases T with
  | zero => rfl
  | succ T => rfl

theorem ct_a : ∀ t j f, ct d (t + j) f t = f t
  | 0, j, f => ct_0 d (0 + j) f
  | t + 1, j, f => by
    rw [show t + 1 + j = t + j + 1 by lib_nat]
    exact ct_a t j (fun i => f (i + 1))

theorem ct_b : ∀ T j f, ct d T f (T + j + 1) = d
  | 0, j, f => rfl
  | T + 1, j, f => by
    rw [show T + 1 + j + 1 = T + j + 1 + 1 by lib_nat]
    exact ct_b T j (fun i => f (i + 1))

theorem ct_p (P : X → Prop) (hd : P d) : ∀ T f, (∀ t j, T = t + j → P (f t)) → ∀ t, P (ct d T f t)
  | 0, f, h, 0 => h 0 0 rfl
  | 0, _, _, _ + 1 => hd
  | T + 1, f, h, 0 => h 0 (T + 1) (by lib_nat)
  | T + 1, f, h, t + 1 => ct_p P hd T (fun i => f (i + 1)) (fun i j e => h (i + 1) j (by rw [e]; lib_nat)) t
end

/-- before or after -/
theorem spl : ∀ n t : Nat, (∃ j, n = t + j) ∨ (∃ j, t = n + j + 1)
  | n, 0 => Or.inl ⟨n, by lib_nat⟩
  | 0, t + 1 => Or.inr ⟨t, by lib_nat⟩
  | n + 1, t + 1 => by
    cases spl n t with
    | inl h =>
      obtain ⟨j, e⟩ := h
      exact Or.inl ⟨j, by rw [e]; lib_nat⟩
    | inr h =>
      obtain ⟨j, e⟩ := h
      exact Or.inr ⟨j, by rw [e]; lib_nat⟩

section
variable {A : Type} (a : A → A → Q) (f : Nat → A → A → Q) (k : Nat → Q) (α β : Nat → A → A) (G : A → Prop) (Ma M : Q) (n : Nat)

/-- **the inequality of the exponents from the first n + 1 steps** -/
theorem ie (ha : ∀ x y, Bd Ma (a x y)) (hM : ratO.le (ratR.add Ma Ma) M) (hf : ∀ t j, n + 1 = t + j → ∀ x y, ratO.le ratR.zero (f t x y))
    (H : ∀ t j, n = t + j → ∀ x x' y y', G x → G x' → G y → G y' →
      ratO.le (ratR.add (ratR.add (a x y) (a x' y')) (f (t + 1) y y')) (ratR.add (k t) (ratR.add (f t x x') (ratR.add (a (α t x) (α (t + 1) y)) (a (β t x') (β (t + 1) y')))))) :
    Ie a (ct (fun _ _ => ratR.zero) (n + 1) f) (ct M n k) (ct (fun x => x) (n + 1) α) (ct (fun x => x) (n + 1) β) G := fun t x x' y y' g1 g2 g3 g4 => by
  cases spl n t with
  | inl h =>
    obtain ⟨j, e⟩ := h
    have q := H t j e x x' y y' g1 g2 g3 g4
    subst e
    have b1 : t + j + 1 = t + 1 + j := by lib_nat
    have c1 := ct_a (fun _ _ => ratR.zero) t (j + 1) f
    have c2 := ct_a (fun _ _ => ratR.zero) (t + 1) j f
    have c3 := ct_a (fun x : A => x) t (j + 1) α
    have c4 := ct_a (fun x : A => x) (t + 1) j α
    have c5 := ct_a (fun x : A => x) t (j + 1) β
    have c6 := ct_a (fun x : A => x) (t + 1) j β
    rw [← b1] at c2 c4 c6
    change ct (fun _ _ => ratR.zero) (t + j + 1) f t = f t at c1
    change ct (fun x : A => x) (t + j + 1) α t = α t at c3
    change ct (fun x : A => x) (t + j + 1) β t = β t at c5
    rw [c1, c2, c3, c4, c5, c6, ct_a M t j k]
    exact q
  | inr h =>
    obtain ⟨j, e⟩ := h
    have f0 : ∀ s u v, ratO.le ratR.zero (ct (fun _ _ => ratR.zero) (n + 1) f s u v) := fun s u v =>
      ct_p (fun _ _ => ratR.zero) (fun F : A → A → Q => ∀ u v, ratO.le ratR.zero (F u v)) (fun _ _ => ratO.le_refl _) (n + 1) f hf s u v
    have z0 := f0 t x x'
    have k1 : ct M n k t = M := by
      rw [e]
      exact ct_b M n j k
    have f1 : ct (fun _ _ => ratR.zero) (n + 1) f (t + 1) = (fun _ _ => ratR.zero) := by
      rw [e, show n + j + 1 + 1 = n + 1 + j + 1 by lib_nat]
      exact ct_b _ (n + 1) j f
    rw [k1, f1]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hM) (to_sub ratR ratO _ _ (ha x y).2)) (to_sub ratR ratO _ _ (ha x' y').2))
      (nn_add ratR ratO _ _ z0 (nn_add ratR ratO _ _ (ha (ct (fun x => x) (n + 1) α t x) (ct (fun x => x) (n + 1) α (t + 1) y)).1 (ha (ct (fun x => x) (n + 1) β t x') (ct (fun x => x) (n + 1) β (t + 1) y')).1))) ?_
    show ratR.add (ratR.add M (ratR.add (ct (fun _ _ => ratR.zero) (n + 1) f t x x') (ratR.add (a (ct (fun x => x) (n + 1) α t x) (ct (fun x => x) (n + 1) α (t + 1) y)) (a (ct (fun x => x) (n + 1) β t x') (ct (fun x => x) (n + 1) β (t + 1) y')))))
      (ratR.neg (ratR.add (ratR.add (a x y) (a x' y')) ratR.zero)) = _
    generalize a (ct (fun x => x) (n + 1) α t x) (ct (fun x => x) (n + 1) α (t + 1) y) = x1
    generalize a (ct (fun x => x) (n + 1) β t x') (ct (fun x => x) (n + 1) β (t + 1) y') = x2
    generalize ct (fun _ _ => ratR.zero) (n + 1) f t x x' = x3
    lib_ring
end

/-- **the product of the constants** -/
theorem pc_c {R : Type} (K : DetChain.CRing R) (c c' : Nat → R) : ∀ n s, (∀ t j, n = t + j → c (s + t) = c' (s + t)) → EndSwap.pc K c s n = EndSwap.pc K c' s n
  | 0, s, h => h 0 0 rfl
  | n + 1, s, h => by
    have h0 : c s = c' s := h 0 (n + 1) (by lib_nat)
    show K.mul (c s) (EndSwap.pc K c (s + 1) n) = K.mul (c' s) (EndSwap.pc K c' (s + 1) n)
    rw [h0, pc_c K c c' n (s + 1) (fun t j e => by
      rw [show s + 1 + t = s + (t + 1) by lib_nat]
      exact h (t + 1) j (by rw [e]; lib_nat))]

end StepsCut
#print axioms StepsCut.ct_0
#print axioms StepsCut.ct_a
#print axioms StepsCut.ct_b
#print axioms StepsCut.ct_p
#print axioms StepsCut.spl
#print axioms StepsCut.ie
#print axioms StepsCut.pc_c
