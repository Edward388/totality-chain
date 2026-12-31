/-
  T153 ((infinity,1)-categories), part 51. found/IC51 — limits in full
  subcategories: a cone in a full subcategory whose image is a limit in X is
  a limit in the full subcategory (cones of X over a diagram of the full
  subcategory, with vertex in it, lie in it: the vertices of a simplex of
  the slice are vertices of its cone point or of the diagram).  So the
  limits of an infinity-topos LocSub L that exist in P(C) and are local are
  limits in the topos.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC50

namespace Found

namespace IC

open Simp

universe w

section fulllim

variable {X : SSet.{w}} {P : (V X).car → Prop} {hP : ∀ {x x' : (V X).car}, (V X).eqv x x' → P x → P x'}
  {K : SSet.{w}} (p : PNat K (FullSub X P hP))

/-- the diagram in X -/
abbrev pI : PNat K X := pcomp p (fullIncl X P hP)

include hP in
/-- the vertices of a slice simplex are those of its cone point and of the diagram -/
theorem psi_vert {n m : Nat} (s : SlS (pI p) n) (hs : ∀ i (hi : i ≤ n), P (mp X (ptD n i hi) s.σ))
    (τ : (K.obj (m : Nat)).car) : ∀ i (hi : i ≤ n + 1 + m), P (mp X (ptD (n + 1 + m) i hi) (s.ψ m τ)) :=
  fun i hi => match split_ic (n + 1) i with
  | .inl hl =>
    have hin : i ≤ n := Nat.le_of_lt_succ hl
    hP ((V X).symm ((V X).trans (mp_resp X (g := dComp (ptD n i hin) (inD n m)) (fun _ _ => rfl) (s.ψ m τ))
      ((V X).trans ((V X).symm (mp_comp X _ _ _)) (mp_eqv X _ (s.ψ_D m τ))))) (hs i hin)
  | .inr ⟨j, e⟩ =>
    have hjm : j ≤ m := le_cancel_r (n + 1) (by rw [← e, Nat.add_comm m (n + 1)]; exact hi)
    hP ((V X).symm ((V X).trans (mp_resp X (g := dComp (ptD m j hjm) (inK n m)) (fun _ _ => e) (s.ψ m τ))
      ((V X).trans ((V X).symm (mp_comp X _ _ _)) (mp_eqv X _ (s.ψ_K m τ))))) ((p.app (m : Nat) τ).2 j hjm)

/-- a slice simplex of X with cone point in the full subcategory lies in it -/
def liftSl {n : Nat} (s : SlS (pI p) n) (hs : ∀ i (hi : i ≤ n), P (mp X (ptD n i hi) s.σ)) : SlS p n where
  σ := ⟨s.σ, hs⟩
  ψ m τ := ⟨s.ψ m τ, psi_vert p s hs τ⟩
  ψ_eqv m {_ _} h := s.ψ_eqv m h
  ψ_nat g τ := s.ψ_nat g τ
  ψ_K m τ := s.ψ_K m τ
  ψ_D m τ := s.ψ_D m τ

include hP in
/-- the cone point lies in the full subcategory when all its faces do -/
theorem sig_full {n : Nat} (σ : (X.obj (n + 1 : Nat)).car)
    (hf : ∀ j, j ≤ n + 1 → ∀ i' (hi' : i' ≤ n), P (mp X (ptD n i' hi') (mp X (face n j) σ))) :
    ∀ i (hi : i ≤ n + 1), P (mp X (ptD (n + 1) i hi) σ) :=
  fun i hi =>
    have hj : ∃ j, j ≤ n + 1 ∧ i ≠ j := match i with
      | 0 => ⟨1, Nat.succ_le_succ (Nat.zero_le n), fun e => Nat.noConfusion e⟩
      | _ + 1 => ⟨0, Nat.zero_le _, fun e => Nat.noConfusion e⟩
    match hj with
    | ⟨j, hjn, hij⟩ =>
      hP ((V X).trans (mp_comp X _ _ _) (mp_resp X (g := ptD (n + 1) i hi) (fun _ _ => sk_dg hij) σ))
        (hf j hjn _ (dg_le_of hjn hi hij))

include hP in
theorem vert_of_eqv {n : Nat} {σ σ' : (X.obj (n : Nat)).car} (e : (X.obj (n : Nat)).eqv σ σ')
    (h : ∀ i (hi : i ≤ n), P (mp X (ptD n i hi) σ')) : ∀ i (hi : i ≤ n), P (mp X (ptD n i hi) σ) :=
  fun i hi => hP ((V X).symm (mp_eqv X _ e)) (h i hi)

/-- full subcategories reflect limits -/
theorem lim_full (c : Cone p) (h : IsLimit (pI p) ((sliceMap p (fullIncl X P hP)).app (0 : Nat) c)) :
    IsLimit p c :=
  ⟨fun x => match h.1 ((sliceMap p (fullIncl X P hP)).app (0 : Nat) x) with
    | ⟨f⟩ => ⟨⟨liftSl p f.1 (sig_full (hP := hP) f.1.σ (le1_cases
        (fun i' hi' => vert_of_eqv (hP := hP) f.2.2.1 c.σ.2 i' hi')
        (fun i' hi' => vert_of_eqv (hP := hP) f.2.1.1 x.σ.2 i' hi'))), f.2.1, f.2.2⟩⟩,
   fun n b hl =>
    match h.2 n (bdryMap (sliceMap p (fullIncl X P hP)) b)
        ((V (Slice (pI p))).trans ((V (Slice (pI p))).symm ((sliceMap p (fullIncl X P hP)).nat (cstL (n + 1)) (b.x 0)))
          ((sliceMap p (fullIncl X P hP)).app_eqv _ hl)) with
    | ⟨σ, hσ⟩ => ⟨liftSl p σ (sig_full (hP := hP) σ.σ (fun j hj i' hi' =>
          vert_of_eqv (hP := hP) (hσ j hj).1 (b.x j).σ.2 i' hi')), hσ⟩⟩

end fulllim

end IC

end Found

#print axioms Found.IC.psi_vert
#print axioms Found.IC.liftSl
#print axioms Found.IC.sig_full
#print axioms Found.IC.lim_full
#print axioms Found.IC.vert_of_eqv
