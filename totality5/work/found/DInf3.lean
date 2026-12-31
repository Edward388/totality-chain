/-
  T116, Scott's D∞, part 3. found/DInf3 — D∞ ≅ [D∞ → D∞]: with ι_n, π_n
  continuous (found/DInf2),
    Ψ(F)_{n+1} = π_n ∘ F ∘ ι_n,  Ψ(F)_0 = p_0 (Ψ(F)_1),
    Φ(z)(y) = ⊔_n ι_n (z_{n+1} (y_n)),
  are continuous, and Φ ∘ Ψ ≈ id, Ψ ∘ Φ ≈ id: an extensional model of the
  untyped λ-calculus in domain theory; it is not trivial (⊥ ≠ ι_0 ⊤).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DInf2

namespace Found

namespace DI

/-- θ' and θ are the same transfer, read in both orders -/
theorem sym : (k : Nat) → ∀ m,
    (∀ x, Eqv (D k) ((ht k m).f x) ((th m k).f x)) ∧ (∀ x, Eqv (D m) ((ht m k).f x) ((th k m).f x))
  | 0, m => ⟨fun x => by rw [th0]; exact eqv_refl _ _, fun x => by rw [ht0]; exact eqv_refl _ _⟩
  | k + 1, 0 => ⟨fun x => by rw [ht0]; exact eqv_refl _ _, fun x => by rw [th0]; exact eqv_refl _ _⟩
  | k + 1, m + 1 =>
    ⟨fun f => eqv_fn (fun u => eqv_trans _ ((sym k m).1 _) (eqv_map (th m k) (eqv_map f (eqv_symm _ ((sym k m).2 u))))),
     fun f => eqv_fn (fun u => eqv_trans _ ((sym k m).2 _) (eqv_map (th k m) (eqv_map f (eqv_symm _ ((sym k m).1 u)))))⟩

def iotaC (n : Nat) : CMap (D n) Dinf :=
  ⟨iota n, iota_mono n, fun c hc m => (th n m).cont c hc⟩

def piC (n : Nat) : CMap Dinf (D n) :=
  ⟨fun z => z.val n, fun h => h n, fun _ _ => (D n).le_refl _⟩

theorem eqv_dinf {z w : Dinf.D} (h : ∀ n, Eqv (D n) (z.val n) (w.val n)) : Eqv Dinf z w :=
  ⟨fun n => (h n).1, fun n => (h n).2⟩

/-- ι_{n+1} ∘ e_n ≈ ι_n -/
theorem iota_e (n : Nat) (x : (D n).D) : Eqv Dinf (iota (n + 1) ((e n).f x)) (iota n x) :=
  eqv_dinf (fun m => (src_up n m).1 x)

/-! ## Ψ : [D∞ → D∞] → D∞ -/

def psiSeq (F : CMap Dinf Dinf) : (n : Nat) → (D n).D
  | 0 => (p 0).f (ccomp (piC 0) (ccomp F (iotaC 0)))
  | n + 1 => ccomp (piC n) (ccomp F (iotaC n))

theorem psi_compat (F : CMap Dinf Dinf) : Compat (psiSeq F)
  | 0 => eqv_refl _ _
  | n + 1 => eqv_fn (fun x =>
      eqv_trans _ ((F.f (iota (n + 1) ((e n).f x))).property n)
        ⟨(F.mono (iota_e n x).1) n, (F.mono (iota_e n x).2) n⟩)

def psi (F : CMap Dinf Dinf) : Dinf.D := ⟨psiSeq F, psi_compat F⟩

theorem chain_mono (A : CPO) (c : Nat → A.D) (hc : Chain A c) {a b : Nat} (h : a ≤ b) : A.le (c a) (c b) := by
  induction h with
  | refl => exact A.le_refl _
  | step _ ih => exact A.le_trans ih (hc _)

/-! ## Φ : D∞ → [D∞ → D∞] -/

def phiTerm (z y : Dinf.D) (n : Nat) : Dinf.D := iota n ((z.val (n + 1)).f (y.val n))

theorem phi_chain (z y : Dinf.D) : Chain Dinf (phiTerm z y) := fun n =>
  Dinf.le_trans (iota_e n _).2 (iota_mono (n + 1) ((D (n + 1)).le_trans
    ((e n).mono ((D n).le_trans ((z.property (n + 1)).2 (y.val n))
      ((p n).mono ((z.val (n + 2)).mono (ep_compat y n)))))
    (ep_le n _)))

def phiF (z : Dinf.D) : CMap Dinf Dinf where
  f y := Dinf.sup (phiTerm z y) (phi_chain z y)
  mono h := sup_mono Dinf _ _ _ _ (fun n => iota_mono n ((z.val (n + 1)).mono (h n)))
  cont c hc := Dinf.sup_least _ _ _ (fun n =>
    Dinf.le_trans (iota_mono n ((z.val (n + 1)).cont _ (fun k => hc k n)))
      (Dinf.le_trans ((iotaC n).cont _ (fun k => (z.val (n + 1)).mono (hc k n)))
        (sup_mono Dinf _ _ _ _ (fun k => Dinf.sup_ub (phiTerm z (c k)) (phi_chain z (c k)) n))))

def phi : CMap Dinf (fn Dinf Dinf) where
  f := phiF
  mono h y := sup_mono Dinf _ _ _ _ (fun n => iota_mono n (h (n + 1) (y.val n)))
  cont c hc y := Dinf.sup_least _ _ _ (fun n =>
    Dinf.le_trans ((iotaC n).cont _ (fun k => hc k (n + 1) (y.val n)))
      (sup_mono Dinf _ _ _ _ (fun k => Dinf.sup_ub (phiTerm (c k) y) (phi_chain (c k) y) n)))

/-! ## Φ ∘ Ψ ≈ id and Ψ ∘ Φ ≈ id -/

theorem phi_psi (F : CMap Dinf Dinf) (y : Dinf.D) : Eqv Dinf ((phiF (psi F)).f y) (F.f y) :=
  ⟨Dinf.sup_least _ _ _ (fun n => Dinf.le_trans (iota_pi (F.f (iota n (y.val n))) n) (F.mono (iota_pi y n))),
   Dinf.le_trans (F.mono (sup_iota y).2)
    (Dinf.le_trans (F.cont _ (iota_chain y))
      (Dinf.sup_least _ _ _ (fun n => Dinf.le_trans (sup_iota (F.f (iota n (y.val n)))).2
        (Dinf.sup_least _ _ _ (fun m =>
          Dinf.le_trans (chain_mono Dinf _ (iota_chain (F.f (iota n (y.val n)))) (Nat.le_add_right m n))
            (Dinf.le_trans
              (iota_mono (m + n) (F.mono (chain_mono Dinf _ (iota_chain y) (Nat.le_add_left n m)) (m + n)))
              (Dinf.sup_ub (phiTerm (psi F) y) (phi_chain (psi F) y) (m + n))))))))⟩

theorem psi_phi_succ (z : Dinf.D) (n : Nat) : Eqv (D (n + 1)) ((psi (phiF z)).val (n + 1)) (z.val (n + 1)) :=
  eqv_fn (fun x =>
    ⟨(D n).sup_least _ _ _ (fun k => (D n).le_trans
        ((th k n).mono ((z.val (k + 1)).mono ((sym k n).1 x).2))
        ((iota_pi z (k + 1)) (n + 1) x)),
     (D n).le_trans
        ((D n).le_trans ((z.val (n + 1)).mono ((ident n).1 x).2) ((ident n).1 _).2)
        ((D n).sup_ub (fun k => ((phiTerm z (iota n x)) k).val n) (fun k => phi_chain z (iota n x) k n) n)⟩)

theorem psi_phi (z : Dinf.D) : Eqv Dinf (psi (phiF z)) z :=
  eqv_dinf (fun n => match n with
    | 0 => eqv_trans _ (eqv_map (p 0) (psi_phi_succ z 0)) (z.property 0)
    | n + 1 => psi_phi_succ z n)

def psiC : CMap (fn Dinf Dinf) Dinf where
  f := psi
  mono {a b} h n := match n with
    | 0 => show (D 0).le ((p 0).f (ccomp (piC 0) (ccomp a (iotaC 0)))) ((p 0).f (ccomp (piC 0) (ccomp b (iotaC 0)))) from
        (p 0).mono (fun x => (h (iota 0 x)) 0)
    | n + 1 => fun x => (h (iota n x)) n
  cont c hc n := match n with
    | 0 => show (D 0).le ((p 0).f (ccomp (piC 0) (ccomp ((fn Dinf Dinf).sup c hc) (iotaC 0)))) _ from
        (D 0).le_trans ((p 0).mono (fun _ => (D 0).le_refl _))
          ((p 0).cont (fun k => ccomp (piC 0) (ccomp (c k) (iotaC 0))) (fun k x => hc k (iota 0 x) 0))
    | n + 1 => fun _ => (D n).le_refl _

/-- D∞ ≅ [D∞ → D∞] (both composites equivalent to identities) -/
theorem iso : (∀ F : CMap Dinf Dinf, Eqv (fn Dinf Dinf) (phi.f (psiC.f F)) F) ∧
    (∀ z : Dinf.D, Eqv Dinf (psiC.f (phi.f z)) z) :=
  ⟨fun F => eqv_fn (fun y => by show Eqv Dinf ((phiF (psi F)).f y) (F.f y); exact phi_psi F y), psi_phi⟩

/-- the model is not trivial -/
theorem nontrivial : ¬ Dinf.le (iota 0 True) Dinf.bot := fun h => h 0 trivial

end DI

end Found

#print axioms Found.DI.sym
#print axioms Found.DI.psi
#print axioms Found.DI.phi
#print axioms Found.DI.phi_psi
#print axioms Found.DI.psi_phi
#print axioms Found.DI.psiC
#print axioms Found.DI.iso
#print axioms Found.DI.nontrivial
#print axioms Found.DI.eqv_dinf
#print axioms Found.DI.iota_e
#print axioms Found.DI.psi_compat
#print axioms Found.DI.chain_mono
#print axioms Found.DI.phi_chain
#print axioms Found.DI.psi_phi_succ
