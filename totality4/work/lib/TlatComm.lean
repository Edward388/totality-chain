/-
  lib/TlatComm.lean — T46 shared library: the Hecke operators T_(p^a), T_(p^b) at a prime p commute on
  translation-invariant lattice functions (and on Gamma_0(N)-invariant ones), via T_(p^k) = Ch_k(T_p, p R)
  (lib/TlatCheb): Ch_k is linear and commutes with T_p and with the scaling R, hence Ch_a Ch_b = Ch_b Ch_a.
    ch_ext, ch_add, ch_neg, ch_sumc, ch_T, ch_R     properties of Ch_k (pointwise)
    ch_comm                                       Ch_a (Ch_b f) = Ch_b (Ch_a f)
    comm_p, comm_pp                               T_p T_(p^k) = T_(p^k) T_p, T_(p^a) T_(p^b) = T_(p^b) T_(p^a)
    comm_pp_G0                                    the same for Gamma_0(N)-invariant f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatCheb
import lib.TlatTinv

namespace LibTlatComm
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibHeckePPs LibTlatLin LibTlatCheb

variable {V : Type} (K : CRing V) (q : Nat)

theorem ch_ext (f g : V × V → V) (h : ∀ w, f w = g w) : ∀ k ω, Ch K q f k ω = Ch K q g k ω := by
  have pair : ∀ k, (∀ ω, Ch K q f k ω = Ch K q g k ω) ∧ (∀ ω, Ch K q f (k + 1) ω = Ch K q g (k + 1) ω) := by
    intro k
    induction k with
    | zero => exact ⟨h, fun ω => tlat_ext K (q + 1) f g h ω⟩
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q f (k + 1)) ω) (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2))))
        = K.add (Tlat K (q + 1) (Ch K q g (k + 1)) ω) (K.neg (sum (toSemi K) (fun _ => Ch K q g k (scl K (sp K q) ω)) (rng (q + 2))))
      rw [tlat_ext K (q + 1) _ _ ih.2, ih.1]
  exact fun k => (pair k).1

theorem ch_add (f g : V × V → V) : ∀ k ω,
    Ch K q (fun w => K.add (f w) (g w)) k ω = K.add (Ch K q f k ω) (Ch K q g k ω) := by
  have pair : ∀ k, (∀ ω, Ch K q (fun w => K.add (f w) (g w)) k ω = K.add (Ch K q f k ω) (Ch K q g k ω)) ∧
      (∀ ω, Ch K q (fun w => K.add (f w) (g w)) (k + 1) ω = K.add (Ch K q f (k + 1) ω) (Ch K q g (k + 1) ω)) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun ω => tlat_add K (q + 1) f g ω⟩
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q (fun w => K.add (f w) (g w)) (k + 1)) ω)
          (K.neg (sum (toSemi K) (fun _ => Ch K q (fun w => K.add (f w) (g w)) k (scl K (sp K q) ω)) (rng (q + 2))))
        = K.add (K.add (Tlat K (q + 1) (Ch K q f (k + 1)) ω) (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2)))))
          (K.add (Tlat K (q + 1) (Ch K q g (k + 1)) ω) (K.neg (sum (toSemi K) (fun _ => Ch K q g k (scl K (sp K q) ω)) (rng (q + 2)))))
      rw [tlat_ext K (q + 1) _ _ ih.2, tlat_add, ih.1,
        show sum (toSemi K) (fun _ => K.add (Ch K q f k (scl K (sp K q) ω)) (Ch K q g k (scl K (sp K q) ω))) (rng (q + 2))
          = K.add (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2)))
              (sum (toSemi K) (fun _ => Ch K q g k (scl K (sp K q) ω)) (rng (q + 2))) from sum_add (toSemi K) _ _ _]
      show _ = K.add (K.add _ _) (K.add _ _)
      lib_ring
  exact fun k => (pair k).1

theorem ch_neg (f : V × V → V) : ∀ k ω, Ch K q (fun w => K.neg (f w)) k ω = K.neg (Ch K q f k ω) := by
  have pair : ∀ k, (∀ ω, Ch K q (fun w => K.neg (f w)) k ω = K.neg (Ch K q f k ω)) ∧
      (∀ ω, Ch K q (fun w => K.neg (f w)) (k + 1) ω = K.neg (Ch K q f (k + 1) ω)) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun ω => tlat_neg K (q + 1) f ω⟩
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q (fun w => K.neg (f w)) (k + 1)) ω)
          (K.neg (sum (toSemi K) (fun _ => Ch K q (fun w => K.neg (f w)) k (scl K (sp K q) ω)) (rng (q + 2))))
        = K.neg (K.add (Tlat K (q + 1) (Ch K q f (k + 1)) ω) (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2)))))
      rw [tlat_ext K (q + 1) _ _ ih.2, tlat_neg, ih.1, sum_neg]
      lib_ring
  exact fun k => (pair k).1

theorem ch_sumc {A : Type} (f : V × V → V) (l : List A) : ∀ k ω,
    Ch K q (fun w => sum (toSemi K) (fun _ => f w) l) k ω = sum (toSemi K) (fun _ => Ch K q f k ω) l := by
  have pair : ∀ k, (∀ ω, Ch K q (fun w => sum (toSemi K) (fun _ => f w) l) k ω = sum (toSemi K) (fun _ => Ch K q f k ω) l) ∧
      (∀ ω, Ch K q (fun w => sum (toSemi K) (fun _ => f w) l) (k + 1) ω = sum (toSemi K) (fun _ => Ch K q f (k + 1) ω) l) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun ω => tlat_sumc K (q + 1) f ω l⟩
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q (fun w => sum (toSemi K) (fun _ => f w) l) (k + 1)) ω)
          (K.neg (sum (toSemi K) (fun _ => Ch K q (fun w => sum (toSemi K) (fun _ => f w) l) k (scl K (sp K q) ω)) (rng (q + 2))))
        = sum (toSemi K) (fun _ => K.add (Tlat K (q + 1) (Ch K q f (k + 1)) ω)
            (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2))))) l
      rw [tlat_ext K (q + 1) _ _ ih.2, tlat_sumc, ih.1,
        show sum (toSemi K) (fun _ => K.add (Tlat K (q + 1) (Ch K q f (k + 1)) ω)
            (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2))))) l
          = K.add (sum (toSemi K) (fun _ => Tlat K (q + 1) (Ch K q f (k + 1)) ω) l)
              (sum (toSemi K) (fun _ => K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2)))) l)
          from sum_add (toSemi K) _ _ _, sum_neg K _ l,
        sum_swap (toSemi K) (fun _ _ => Ch K q f k (scl K (sp K q) ω)) l (rng (q + 2))]
  exact fun k => (pair k).1

theorem ch_T (f : V × V → V) : ∀ k ω, Ch K q (fun w => Tlat K (q + 1) f w) k ω = Tlat K (q + 1) (Ch K q f k) ω := by
  have pair : ∀ k, (∀ ω, Ch K q (fun w => Tlat K (q + 1) f w) k ω = Tlat K (q + 1) (Ch K q f k) ω) ∧
      (∀ ω, Ch K q (fun w => Tlat K (q + 1) f w) (k + 1) ω = Tlat K (q + 1) (Ch K q f (k + 1)) ω) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q (fun w => Tlat K (q + 1) f w) (k + 1)) ω)
          (K.neg (sum (toSemi K) (fun _ => Ch K q (fun w => Tlat K (q + 1) f w) k (scl K (sp K q) ω)) (rng (q + 2))))
        = Tlat K (q + 1) (fun w => K.add (Tlat K (q + 1) (Ch K q f (k + 1)) w)
            (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) w)) (rng (q + 2))))) ω
      rw [tlat_ext K (q + 1) _ _ ih.2, tlat_add, tlat_neg, tlat_sumc, ih.1, LibTlatHomog.tlat_scl]
  exact fun k => (pair k).1

theorem ch_R (f : V × V → V) : ∀ k ω,
    Ch K q (fun w => f (scl K (sp K q) w)) k ω = Ch K q f k (scl K (sp K q) ω) := by
  have pair : ∀ k, (∀ ω, Ch K q (fun w => f (scl K (sp K q) w)) k ω = Ch K q f k (scl K (sp K q) ω)) ∧
      (∀ ω, Ch K q (fun w => f (scl K (sp K q) w)) (k + 1) ω = Ch K q f (k + 1) (scl K (sp K q) ω)) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun ω => (LibTlatHomog.tlat_scl K (q + 1) f _ ω).symm⟩
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q (fun w => f (scl K (sp K q) w)) (k + 1)) ω)
          (K.neg (sum (toSemi K) (fun _ => Ch K q (fun w => f (scl K (sp K q) w)) k (scl K (sp K q) ω)) (rng (q + 2))))
        = K.add (Tlat K (q + 1) (Ch K q f (k + 1)) (scl K (sp K q) ω))
            (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) (scl K (sp K q) ω))) (rng (q + 2))))
      rw [tlat_ext K (q + 1) _ _ ih.2, ← LibTlatHomog.tlat_scl, ih.1]
  exact fun k => (pair k).1

/-- **Ch_a and Ch_b commute.** -/
theorem ch_comm (f : V × V → V) (b : Nat) : ∀ a ω, Ch K q (Ch K q f b) a ω = Ch K q (Ch K q f a) b ω := by
  have pair : ∀ a, (∀ ω, Ch K q (Ch K q f b) a ω = Ch K q (Ch K q f a) b ω) ∧
      (∀ ω, Ch K q (Ch K q f b) (a + 1) ω = Ch K q (Ch K q f (a + 1)) b ω) := by
    intro a
    induction a with
    | zero => exact ⟨fun _ => rfl, fun ω => (ch_T K q f b ω).symm⟩
    | succ a ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      show K.add (Tlat K (q + 1) (Ch K q (Ch K q f b) (a + 1)) ω)
          (K.neg (sum (toSemi K) (fun _ => Ch K q (Ch K q f b) a (scl K (sp K q) ω)) (rng (q + 2))))
        = Ch K q (fun w => K.add (Tlat K (q + 1) (Ch K q f (a + 1)) w)
            (K.neg (sum (toSemi K) (fun _ => Ch K q f a (scl K (sp K q) w)) (rng (q + 2))))) b ω
      rw [ch_add, ch_neg, ch_sumc, ch_T, ch_R, tlat_ext K (q + 1) _ _ ih.2, ih.1]
  exact fun a => (pair a).1

section
variable (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)

/-- **T_p and T_(p^k) commute.** -/
theorem comm_p (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω) (k : Nat) (ω : V × V) :
    Tlat K (q + 1) (fun w => Tlat K (e k) f w) ω = Tlat K (e k) (fun w => Tlat K (q + 1) f w) ω := by
  rw [tlat_ext K (q + 1) _ _ (cheb_eq K q hp e he f hfT k), ← ch_T,
    cheb_eq K q hp e he (fun w => Tlat K (q + 1) f w) (fun b ω => LibTlatTinv.tlat_Tinv K (q + 1) f hfT b ω) k ω]

/-- **T_(p^a) and T_(p^b) commute.** -/
theorem comm_pp (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω) (a b : Nat) (ω : V × V) :
    Tlat K (e a) (fun w => Tlat K (e b) f w) ω = Tlat K (e b) (fun w => Tlat K (e a) f w) ω := by
  rw [cheb_eq K q hp e he (fun w => Tlat K (e b) f w) (fun c ω => LibTlatTinv.tlat_Tinv K (e b) f hfT c ω) a ω,
    cheb_eq K q hp e he (fun w => Tlat K (e a) f w) (fun c ω => LibTlatTinv.tlat_Tinv K (e a) f hfT c ω) b ω,
    ch_ext K q _ _ (cheb_eq K q hp e he f hfT b) a ω, ch_ext K q _ _ (cheb_eq K q hp e he f hfT a) b ω, ch_comm]

theorem comm_pp_G0 (Nl : Nat) (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (f : V × V → V) (hf : ∀ γ, LibGamma0.G0 LibSL2Z.Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω) (a b : Nat) (ω : V × V) :
    Tlat K (e a) (fun w => Tlat K (e b) f w) ω = Tlat K (e b) (fun w => Tlat K (e a) f w) ω :=
  comm_pp K q hp e he f (fun c ω => hf _ (LibGamma0.g0_e12 LibSL2Z.Z (Nl : Int) c) ω) a b ω
end

end LibTlatComm

#print axioms LibTlatComm.ch_ext
#print axioms LibTlatComm.ch_add
#print axioms LibTlatComm.ch_neg
#print axioms LibTlatComm.ch_sumc
#print axioms LibTlatComm.ch_T
#print axioms LibTlatComm.ch_R
#print axioms LibTlatComm.ch_comm
#print axioms LibTlatComm.comm_p
#print axioms LibTlatComm.comm_pp
#print axioms LibTlatComm.comm_pp_G0
