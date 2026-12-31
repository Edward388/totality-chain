/-
  T153 ((infinity,1)-categories), part 29. found/IC29 — extension along
  Lambda^2_1 x B ∪ Delta^2 x A ⊂ Delta^2 x B, III: vertex lifts, the
  agreement of boundary faces (GC) from the boundary compatibilities, and
  the section of EL -> B (IC15).  Result (lam_ext): for every subcomplex A
  of a simplicial set B and every quasi-category X, each map
  Lambda^2_1 x B ∪ Delta^2 x A -> X extends to Delta^2 x B -> X
  (inside the classical point).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC28

namespace Found

namespace IC

open Simp

universe w

variable (Kw : ClW.{w}) (Kc : CP.Classical') {B X : SSet.{w}} {A : Sub B} {F : PMap (LA A) X} (hQ : Quasi X)

/-- over a simplex of A the extension is F itself -/
def elA {n : Nat} (β : (B.obj (n : Nat)).car) (hA : A.P n β) : EL A F n :=
  ⟨β, { app := fun q z => F.app q (pt z β) (.inr (A.P_map (prV z) β hA))
        app_eqv := fun q {_ _} e => F.app_eqv q ⟨e.1, mp_resp B e.2 β⟩ _ _
        nat := fun {q' _} g z => (X.obj _).trans
          (F.app_eqv q' (z := pt (mp (Pr.{w} n) g z) β) (z' := mp (SProd (Simp.{w} 2) B) g (pt z β))
            ⟨fun _ _ => rfl, (B.obj _).symm (mp_comp B g (prV z) β)⟩ _ _)
          (F.nat g (pt z β) (.inr (A.P_map (prV z) β hA))) },
    fun q _ h => F.app_eqv q (((SProd (Simp.{w} 2) B).obj _).refl _) _ h⟩

section vertex

variable (β : (B.obj (0 : Nat)).car)

def Can0 {q : Nat} (z : ((Pr.{w} 0).obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  ∃ hl : Lam z.1.down, (X.obj (q : Nat)).eqv x (F.app q (pt z β) (.inl hl))

theorem lam_of_A0 {q : Nat} {z : ((Pr.{w} 0).obj (q : Nat)).car} (h : (A0.{w} (n := 0)).P q z) : Lam z.1.down :=
  match h with
  | .inl (.inl h0) => .inl h0
  | .inl (.inr h2) => .inr h2
  | .inr ⟨_, hy, hv⟩ =>
    have e0 : (prV z).f 0 = 0 := Nat.eq_zero_of_le_zero ((prV z).bound 0 (Nat.zero_le q))
    absurd (e0.trans (Nat.eq_zero_of_le_zero hy).symm) (hv 0 (Nat.zero_le q))

def canMap0 : PMap (A0.{w} (n := 0)) X where
  app q z h := F.app q (pt z β) (.inl (lam_of_A0 h))
  app_eqv q {_ _} e _ _ := F.app_eqv q ⟨e.1, mp_resp B e.2 β⟩ _ _
  nat {q' _} g z _ := (X.obj _).trans
    (F.app_eqv q' (z := pt (mp (Pr.{w} 0) g z) β) (z' := mp (SProd (Simp.{w} 2) B) g (pt z β))
      ⟨fun _ _ => rfl, (B.obj _).symm (mp_comp B g (prV z) β)⟩ _ _) (F.nat g _ _)

/-- the vertex [0] -> [q] -/
def v0 (q : Nat) : DHom 0 q := ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Nat.zero_le q⟩

include Kw hQ in
theorem liftEL0 : ∃ e : EL A F 0, (B.obj (0 : Nat)).eqv e.β β :=
  match Kw.lem (A.P 0 β) with
  | .inl hA => ⟨elA β hA, (B.obj _).refl _⟩
  | .inr nA => match prism_ext Kw hQ (canMap0 β (F := F)) with
    | ⟨φ, hφ⟩ => ⟨⟨β, φ, fun q z h => match h with
        | .inl hl => (X.obj _).trans (hφ q z (.inl hl))
            (F.app_eqv q (((SProd (Simp.{w} 2) B).obj _).refl _) _ _)
        | .inr hAv =>
          have e : (B.obj (0 : Nat)).eqv (mp B (v0 q) (mp B (prV z) β)) β :=
            (B.obj _).trans (mp_comp B _ _ β) (mp_idl B _ (fun _ hi =>
              (Nat.eq_zero_of_le_zero ((prV z).bound 0 (Nat.zero_le q))).trans (Nat.eq_zero_of_le_zero hi).symm) β)
          absurd (A.P_eqv 0 e (A.P_map (v0 q) _ hAv)) nA⟩, (B.obj _).refl _⟩

end vertex

/-- the faces x_j of an edge of EL agree trivially -/
theorem gc1 (xs : Nat → EL A F 0) : ∀ q (u : DHom q 2) (w w' : DHom q 0) (j j' : Nat), j < j' → j' ≤ 0 + 1 →
    (∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r)) →
    (X.obj (q : Nat)).eqv ((xs j).φ.app q (⟨u⟩, ⟨w⟩)) ((xs j').φ.app q (⟨u⟩, ⟨w'⟩))
  | q, _, w, w', j, j', hjj, hj', hw => by
    have e := hw 0 (Nat.zero_le q)
    rw [Nat.eq_zero_of_le_zero (w.bound 0 (Nat.zero_le q)), Nat.eq_zero_of_le_zero (w'.bound 0 (Nat.zero_le q))] at e
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hjj hj'))
    have hj1 : j' = 1 := Nat.le_antisymm hj' (Nat.lt_of_le_of_lt (Nat.zero_le j) hjj)
    subst hj0; subst hj1
    rw [sk_ge (Nat.le_refl 0), sk_lt (Nat.succ_pos 0)] at e
    exact Nat.noConfusion e

/-- the faces of a boundary of EL agree where they meet -/
theorem gcB {n : Nat} (b : Bdry (ELS A F) n) : ∀ q (u : DHom q 2) (w w' : DHom q (n + 1)) (j j' : Nat), j < j' →
    j' ≤ n + 1 + 1 → (∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r)) →
    (X.obj (q : Nat)).eqv ((b.x j).φ.app q (⟨u⟩, ⟨w⟩)) ((b.x j').φ.app q (⟨u⟩, ⟨w'⟩))
  | _, _, _, _, _, 0, hjj, _, _ => absurd hjj (Nat.not_lt_zero _)
  | q, u, w, w', j, J + 1, hjj, hj', hw =>
    have hjJ : j ≤ J := Nat.le_of_lt_succ hjj
    have hJ : J ≤ n + 1 := Nat.le_of_succ_le_succ hj'
    have hj : j ≤ n + 1 := Nat.le_trans hjJ hJ
    have hmiss : ∀ r, r ≤ q → w'.f r ≠ j := fun r hr e => sk_ne j (w.f r) (by
      rw [hw r hr, e, sk_lt (Nat.lt_succ_of_le hjJ)])
    have ht := unsk_spec w' hj hmiss
    have hwt : ∀ r, r ≤ q → w.f r = sk J ((unsk w' j hj).f r) := fun r hr =>
      sk_inj ((hw r hr).trans (by rw [ht r hr]; exact sk_sk hjJ _))
    let t := unsk w' j hj
    have m1 : (X.obj (q : Nat)).eqv ((b.x j).φ.app q (⟨u⟩, ⟨w⟩)) ((b.x j).φ.app q (⟨u⟩, ⟨dComp t (face n J)⟩)) :=
      (b.x j).φ.app_eqv q (x := (⟨u⟩, ⟨w⟩)) (y := (⟨u⟩, ⟨dComp t (face n J)⟩)) ⟨fun _ _ => rfl, hwt⟩
    have m2 : (X.obj (q : Nat)).eqv ((b.x j).φ.app q (⟨u⟩, ⟨dComp t (face n J)⟩))
        ((b.x (J + 1)).φ.app q (⟨u⟩, ⟨dComp t (face n j)⟩)) :=
      (X.obj _).symm ((b.compat j J hjJ hJ).2 q (⟨u⟩, ⟨t⟩))
    have m3 : (X.obj (q : Nat)).eqv ((b.x (J + 1)).φ.app q (⟨u⟩, ⟨dComp t (face n j)⟩))
        ((b.x (J + 1)).φ.app q (⟨u⟩, ⟨w'⟩)) :=
      (b.x (J + 1)).φ.app_eqv q (x := (⟨u⟩, ⟨dComp t (face n j)⟩)) (y := (⟨u⟩, ⟨w'⟩))
        ⟨fun _ _ => rfl, fun r hr => (ht r hr).symm⟩
    (X.obj _).trans m1 ((X.obj _).trans m2 m3)

include Kw Kc hQ in
/-- Lambda^2_1 x B ∪ Delta^2 x A ⊂ Delta^2 x B: quasi-categories extend along it -/
theorem lam_ext (A : Sub B) (F : PMap (LA A) X) :
    ∃ Φ : PNat (SProd (Simp.{w} 2) B) X, ∀ q (z : ((SProd (Simp.{w} 2) B).obj (q : Nat)).car)
      (h : (LA A).P q z), (X.obj (q : Nat)).eqv (Φ.app q z) (F.app q z h) :=
  have L0 : ∀ β : (B.obj (0 : Nat)).car, ∃ e : ((ELS A F).obj (0 : Nat)).car,
      (B.obj (0 : Nat)).eqv ((piL A F).app (0 : Nat) e) β := fun β => liftEL0 Kw hQ β
  have L1 : ∀ (τ : (B.obj (1 : Nat)).car) (b0 b1 : ((ELS A F).obj (0 : Nat)).car),
      (B.obj (0 : Nat)).eqv ((piL A F).app (0 : Nat) b0) (dd B 0 τ) →
      (B.obj (0 : Nat)).eqv ((piL A F).app (0 : Nat) b1) (dd B 1 τ) →
      ∃ e : ((ELS A F).obj (1 : Nat)).car, (B.obj (1 : Nat)).eqv ((piL A F).app (1 : Nat) e) τ ∧
        ((ELS A F).obj (0 : Nat)).eqv (dd (ELS A F) 0 e) b0 ∧ ((ELS A F).obj (0 : Nat)).eqv (dd (ELS A F) 1 e) b1 :=
    fun τ b0 b1 h0 h1 =>
      match liftEL Kw Kc hQ (M := 0) τ (fun j => match j with | 0 => b0 | _ + 1 => b1)
          (fun j hj => match j, hj with
            | 0, _ => h0
            | 1, _ => h1
            | _ + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _))
          (gc1 _) with
      | ⟨e, he, hf⟩ => ⟨e, he, hf 0 (Nat.zero_le _), hf 1 (Nat.le_refl _)⟩
  have L2 : ∀ (n : Nat) (τ : (B.obj (n + 2 : Nat)).car) (b : Bdry (ELS A F) n),
      (∀ j, j ≤ n + 2 → (B.obj (n + 1 : Nat)).eqv ((piL A F).app (n + 1 : Nat) (b.x j)) (dd B j τ)) →
      ∃ e : ((ELS A F).obj (n + 2 : Nat)).car, (B.obj (n + 2 : Nat)).eqv ((piL A F).app (n + 2 : Nat) e) τ ∧
        BFills b e :=
    fun n τ b hb => match liftEL Kw Kc hQ (M := n + 1) τ b.x hb (gcB b) with
      | ⟨e, he, hf⟩ => ⟨e, he, hf⟩
  ext_of_sec A F (secN Kw Kc (piL A F) L0 L1 L2) (fun n β => secN_proj Kw Kc (piL A F) L0 L1 L2 n β)

end IC

end Found

#print axioms Found.IC.liftEL0
#print axioms Found.IC.gc1
#print axioms Found.IC.gcB
#print axioms Found.IC.lam_ext
#print axioms Found.IC.lam_of_A0
