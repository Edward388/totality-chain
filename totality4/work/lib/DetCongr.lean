/-
  lib/DetCongr.lean — T46 shared library: determinants respect congruences modulo any ideal (agent1 LGL
  TowerExists: reading det(xI − A) modulo t^N; also det mod p). An ideal is given by a predicate I with
  I 0, closure under addition and under multiplication by any element.
    ideal_sum    I holds for every term ⇒ I holds for the sum
    det_congr    A ≡ B entrywise (mod I) ⇒ det A ≡ det B (mod I)
    det_congr_div  the same for I = t^N R (lib/FrobLift Div)
    det_shift_congr   α ≡ β (mod t^N) ⇒ det(αI − A) ≡ det(βI − A)
    charpoly_const_div   det(αI − A) = 0, α ∈ t^N R ⇒ det(−A) ∈ t^N R
    charpoly_nonzero, charpoly_nonzero_map   det(−A) ∉ t^N R (e.g. by one reduction map) ⇒ α ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetTrick
import lib.RootZeroHom

namespace LibDetCongr
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (I : R → Prop) (hz : I K.zero) (ha : ∀ a b, I a → I b → I (K.add a b))
  (hm : ∀ a b, I a → I (K.mul b a))

include hz ha in
theorem ideal_sum {A : Type} (f : A → R) : ∀ l : List A, (∀ a, a ∈ l → I (f a)) → I (sum (toSemi K) f l)
  | [], _ => hz
  | a :: l, h => ha _ _ (h a (List.Mem.head l)) (ideal_sum f l (fun b hb => h b (List.Mem.tail a hb)))

include hz ha hm in
/-- **A ≡ B (mod I) entrywise ⇒ det A ≡ det B (mod I).** -/
theorem det_congr : ∀ (n : Nat) (A B : Nat → Nat → R), (∀ i j, i < n → j < n → I (K.add (A i j) (K.neg (B i j)))) →
    I (K.add (det K n A) (K.neg (det K n B)))
  | 0, _, _, _ => by
    show I (K.add K.one (K.neg K.one))
    have e : K.add K.one (K.neg K.one) = K.zero := by lib_ring
    rw [e]; exact hz
  | n + 1, A, B, h => by
    have e : K.add (det K (n + 1) A) (K.neg (det K (n + 1) B))
        = sum (toSemi K) (fun j => K.add (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))
            (K.neg (K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j))))) (rng (n + 1)) := by
      show K.add (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)))
        (K.neg (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j))) (rng (n + 1)))) = _
      rw [← sum_neg K (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j)))]
      exact (sum_add (toSemi K) _ _ _).symm
    rw [e]
    refine ideal_sum K I hz ha _ _ (fun j hj => ?_)
    have hjn := LibBinom.mem_rng hj
    have hminor := det_congr n (minor A j) (minor B j) (fun i k hi hk => by
      show I (K.add (A (i + 1) (cond (Nat.blt k j) k (k + 1))) (K.neg (B (i + 1) (cond (Nat.blt k j) k (k + 1)))))
      apply h
      · exact Nat.succ_lt_succ hi
      · cases Nat.blt k j
        · exact Nat.succ_lt_succ hk
        · exact Nat.lt_succ_of_lt hk)
    have h0 := h 0 j (Nat.succ_pos n) hjn
    have e2 : K.add (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (K.neg (K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j))))
        = K.add (K.mul (K.mul (sg K j) (det K n (minor A j))) (K.add (A 0 j) (K.neg (B 0 j))))
            (K.mul (K.mul (sg K j) (B 0 j)) (K.add (det K n (minor A j)) (K.neg (det K n (minor B j))))) := by lib_ring
    rw [e2]
    exact ha _ _ (hm _ _ h0) (hm _ _ hminor)

/-- **det mod t^N.** -/
theorem det_congr_div (t : R) (N n : Nat) (A B : Nat → Nat → R)
    (h : ∀ i j, i < n → j < n → LibFrobLift.Div K t N (K.add (A i j) (K.neg (B i j)))) :
    LibFrobLift.Div K t N (K.add (det K n A) (K.neg (det K n B))) :=
  det_congr K (LibFrobLift.Div K t N) (LibFrobLift.div_zero K t N)
    (fun _ _ x y => LibFrobLift.div_add K t N x y)
    (fun _ b x => by
      obtain ⟨s, hs⟩ := x
      exact ⟨K.mul b s, by rw [hs]; lib_ring⟩) n A B h

/-- **α ≡ β (mod t^N) ⇒ det(αI − A) ≡ det(βI − A) (mod t^N).** -/
theorem det_shift_congr (t : R) (N n : Nat) (A : Nat → Nat → R) (α β : R)
    (h : LibFrobLift.Div K t N (K.add α (K.neg β))) :
    LibFrobLift.Div K t N (K.add (det K n (LibDetTrick.shiftM K α A)) (K.neg (det K n (LibDetTrick.shiftM K β A)))) :=
  det_congr_div K t N n _ _ (fun i j _ _ => by
    obtain ⟨s, hs⟩ := h
    refine ⟨K.mul s (LibDet.idM K i j), ?_⟩
    show K.add (K.add (K.mul α (LibDet.idM K i j)) (K.neg (A i j))) (K.neg (K.add (K.mul β (LibDet.idM K i j)) (K.neg (A i j)))) = _
    have e : K.add (K.add (K.mul α (LibDet.idM K i j)) (K.neg (A i j))) (K.neg (K.add (K.mul β (LibDet.idM K i j)) (K.neg (A i j))))
        = K.mul (K.add α (K.neg β)) (LibDet.idM K i j) := by lib_ring
    rw [e, hs]; lib_ring)

/-- **A root α of det(xI − A) in t^N R forces det(−A) = det(0·I − A) into t^N R.** -/
theorem charpoly_const_div (t : R) (N n : Nat) (A : Nat → Nat → R) (α : R)
    (hroot : det K n (LibDetTrick.shiftM K α A) = K.zero) (hα : LibFrobLift.Div K t N α) :
    LibFrobLift.Div K t N (det K n (LibDetTrick.shiftM K K.zero A)) := by
  have h := det_shift_congr K t N n A α K.zero (by
    obtain ⟨s, hs⟩ := hα; exact ⟨s, by rw [← hs]; lib_ring⟩)
  obtain ⟨s, hs⟩ := h
  rw [hroot] at hs
  refine ⟨K.neg s, ?_⟩
  have e : det K n (LibDetTrick.shiftM K K.zero A)
      = K.neg (K.add K.zero (K.neg (det K n (LibDetTrick.shiftM K K.zero A)))) := by lib_ring
  rw [e, hs]; lib_ring

/-- **Non-vanishing test**: det(αI − A) = 0, det(−A) ∉ t^N R and α ≡ a (mod t^N) ⇒ a ∉ t^N R and α ∉ t^N R
    (in particular α ≠ 0). -/
theorem charpoly_nonzero (t : R) (N n : Nat) (A : Nat → Nat → R) (α a : R)
    (hroot : det K n (LibDetTrick.shiftM K α A) = K.zero)
    (hc : ¬ LibFrobLift.Div K t N (det K n (LibDetTrick.shiftM K K.zero A)))
    (happ : LibFrobLift.Div K t N (K.add α (K.neg a))) :
    ¬ LibFrobLift.Div K t N a ∧ ¬ LibFrobLift.Div K t N α ∧ α ≠ K.zero := by
  have nα : ¬ LibFrobLift.Div K t N α := fun h => hc (charpoly_const_div K t N n A α hroot h)
  refine ⟨fun ha' => nα ?_, nα, fun h0 => nα (by rw [h0]; exact LibFrobLift.div_zero K t N)⟩
  have e : α = K.add (K.add α (K.neg a)) a := by lib_ring
  rw [e]; exact LibFrobLift.div_add K t N happ ha'

/-- **The same with the constant term checked by one reduction map φ (φ(t)^N = 0, φ(det(−A)) ≠ 0).** -/
theorem charpoly_nonzero_map {S : Type} (L : CRing S) (φ : R → S) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
    (hone : φ K.one = L.one) (t : R) (N n : Nat) (A : Nat → Nat → R) (α : R)
    (hroot : det K n (LibDetTrick.shiftM K α A) = K.zero) (ht : pw L (φ t) N = L.zero)
    (hc : φ (det K n (LibDetTrick.shiftM K K.zero A)) ≠ L.zero) : α ≠ K.zero := by
  intro h0
  have hd := charpoly_const_div K t N n A α hroot (by rw [h0]; exact LibFrobLift.div_zero K t N)
  exact LibRootZeroHom.not_div_of_map K L φ hmul hone t N _ ht hc hd

end LibDetCongr

#print axioms LibDetCongr.ideal_sum
#print axioms LibDetCongr.det_congr
#print axioms LibDetCongr.det_congr_div
#print axioms LibDetCongr.det_shift_congr
#print axioms LibDetCongr.charpoly_const_div
#print axioms LibDetCongr.charpoly_nonzero
#print axioms LibDetCongr.charpoly_nonzero_map
