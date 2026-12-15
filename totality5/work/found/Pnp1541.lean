/-
  T330 piece 1541. found/Pnp1541 -- the compares of the skeleton entry check (route (a)-2, PNP_MAP
  note 91 progress 174, step (c2-c)): SkCAt compares R + 16 with R + 17 by value (EqVAt, Pnp1535),
  makes 2^s on R + 18 (Pow2At, Pnp1536, from a copy of the s supply), compares the length chunk on
  R + 15 with it, and puts the kept node number of R + 21 back on R + 6. skc_run: either the run
  rejects (reaches Nn), or it reaches e with binV (R + 16) = binV (R + 17) and binV (R + 15) = 2^s at
  the start, R + 6 holding the kept node, R + 15 .. R + 18 and R + 20 .. R + 22 empty, the s supply kept,
  and every other register as at the start.

  SkCAt; skc_run.
    * SkCAt; skc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1540
import found.Pnp1535

namespace Found.Pnp1541

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1179 (pw)
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1325 (nb)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1420 (MvcAt mvc_run)
open Found.Pnp1536 (Pow2At pow2_run)
open Found.Pnp1535 (eqV EqVAt eqv_run eqV_sound)

/-- The compares of the skeleton entry check. -/
structure SkCAt (q : List IIns) (o k R o1 o2 o3 o4 o5 m5 e Nn : Nat) : Prop where
  e1 : EqVAt q o (R + 16) (R + 17) o1 Nn
  cs : CopyAt q o1 (R + 12) (R + 22) (R + 20) o2
  pw : Pow2At q o2 (R + 22) (R + 18) o3
  e2 : EqVAt q o3 (R + 15) (R + 18) o4 Nn
  cl : ClrAt q o4 (R + 6) o5
  mv : MvcAt q o5 (R + 21) (R + 6) (R + 20) e m5

theorem skc_run (xs : List (List Bool)) (q : List IIns) (o k R o1 o2 o3 o4 o5 m5 e Nn : Nat)
    (he : SkCAt q o k R o1 o2 o3 o4 o5 m5 e Nn) (s : Nat) (l m lb p : List Bool) (x : Nat -> List Bool)
    (h16 : x (R + 16) = l) (h17 : x (R + 17) = m) (h15 : x (R + 15) = lb) (h21 : x (R + 21) = p)
    (h12 : x (R + 12) = onesL s) (h18 : x (R + 18) = []) (h20 : x (R + 20) = []) (h22 : x (R + 22) = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x e y /\ binV l = binV m /\ binV lb = pw 2 s /\ y (R + 6) = p /\
        y (R + 15) = [] /\ y (R + 16) = [] /\ y (R + 17) = [] /\ y (R + 18) = [] /\ y (R + 20) = [] /\
        y (R + 21) = [] /\ y (R + 22) = [] /\ y (R + 12) = onesL s /\
        forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 15) = false -> Nat.beq i (R + 16) = false ->
          Nat.beq i (R + 17) = false -> Nat.beq i (R + 18) = false -> Nat.beq i (R + 20) = false ->
          Nat.beq i (R + 21) = false -> Nat.beq i (R + 22) = false -> Nat.beq i (R + 12) = false -> y i = x i) \/
      IRuns xs q N o x Nn y := by
  obtain ⟨N1, y1, R1, acc1, k1⟩ := eqv_run xs q o (R + 16) (R + 17) o1 Nn he.e1 (nb R 16 17 rfl) (nb R 17 16 rfl)
    l m x h16 h17
  cases q1 : eqV l m with
  | false =>
    rw [q1] at R1
    exact ⟨N1, y1, Or.inr R1⟩
  | true =>
    rw [q1] at R1
    obtain ⟨c16, c17⟩ := acc1 q1
    have K1 : forall c, Nat.beq c 16 = false -> Nat.beq c 17 = false -> y1 (R + c) = x (R + c) :=
      fun c a b => k1 _ (nb R c 16 a) (nb R c 17 b)
    obtain ⟨N2, y2, _, R2, t12, t22, t20, k2⟩ := copy_run xs q o1 (R + 12) (R + 22) (R + 20) o2 he.cs
      (nb R 12 20 rfl) (nb R 22 20 rfl) (nb R 12 22 rfl) (nb R 22 12 rfl) (nb R 20 12 rfl) (onesL s) []
      y1 ((K1 12 rfl rfl).trans h12) ((K1 22 rfl rfl).trans h22) ((K1 20 rfl rfl).trans h20)
    rw [app_nil2] at t22
    have K2 : forall c, Nat.beq c 12 = false -> Nat.beq c 22 = false -> Nat.beq c 20 = false -> y2 (R + c) = y1 (R + c) :=
      fun c a b d => k2 _ (nb R c 12 a) (nb R c 22 b) (nb R c 20 d)
    obtain ⟨N3, y3, R3, _, v18, p22, k3⟩ := pow2_run xs q o2 (R + 22) (R + 18) o3 he.pw (nb R 22 18 rfl) (nb R 18 22 rfl)
      _ y2 t22 ((K2 18 rfl rfl rfl).trans ((K1 18 rfl rfl).trans h18))
    rw [Found.Pnp1326.len_ones1] at v18
    have K3 : forall c, Nat.beq c 22 = false -> Nat.beq c 18 = false -> y3 (R + c) = y2 (R + c) :=
      fun c a b => k3 _ (nb R c 22 a) (nb R c 18 b)
    obtain ⟨N4, y4, R4, acc4, k4⟩ := eqv_run xs q o3 (R + 15) (R + 18) o4 Nn he.e2 (nb R 15 18 rfl) (nb R 18 15 rfl)
      lb _ y3 ((K3 15 rfl rfl).trans ((K2 15 rfl rfl rfl).trans ((K1 15 rfl rfl).trans h15))) rfl
    cases q2 : eqV lb (y3 (R + 18)) with
    | false =>
      rw [q2] at R4
      exact ⟨_, y4, Or.inr (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _
        (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4)⟩
    | true =>
      rw [q2] at R4
      obtain ⟨c15, c18⟩ := acc4 q2
      have K4 : forall c, Nat.beq c 15 = false -> Nat.beq c 18 = false -> y4 (R + c) = y3 (R + c) :=
        fun c a b => k4 _ (nb R c 15 a) (nb R c 18 b)
      obtain ⟨y5, R5, c6, k5⟩ := clr_run xs q o4 (R + 6) o5 he.cl _ y4 rfl
      have K5 : forall c, Nat.beq c 6 = false -> y5 (R + c) = y4 (R + c) := fun c a => k5 _ (nb R c 6 a)
      obtain ⟨N6, y, _, R6, m21, m6, m20, k6⟩ := mvc_run xs q o5 (R + 21) (R + 6) (R + 20) e m5 he.mv
        (nb R 21 20 rfl) (nb R 6 20 rfl) (nb R 21 6 rfl) p [] y5
        ((K5 21 rfl).trans ((K4 21 rfl rfl).trans ((K3 21 rfl rfl).trans ((K2 21 rfl rfl rfl).trans
          ((K1 21 rfl rfl).trans h21))))) c6
        ((K5 20 rfl).trans ((K4 20 rfl rfl).trans ((K3 20 rfl rfl).trans t20)))
      rw [app_nil2] at m6
      have K6 : forall c, Nat.beq c 21 = false -> Nat.beq c 6 = false -> Nat.beq c 20 = false -> y (R + c) = y5 (R + c) :=
        fun c a b d => k6 _ (nb R c 21 a) (nb R c 6 b) (nb R c 20 d)
      have hv : binV lb = pw 2 s := by
        rw [eqV_sound lb _ q2, v18]
      refine ⟨_, y, Or.inl ⟨iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
        (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5) R6,
        eqV_sound l m q1, hv, m6, ?_, ?_, ?_, ?_, m20, m21, ?_, ?_, ?_⟩⟩
      · exact (K6 15 rfl rfl rfl).trans ((K5 15 rfl).trans c15)
      · exact (K6 16 rfl rfl rfl).trans ((K5 16 rfl).trans ((K4 16 rfl rfl).trans ((K3 16 rfl rfl).trans
          ((K2 16 rfl rfl rfl).trans c16))))
      · exact (K6 17 rfl rfl rfl).trans ((K5 17 rfl).trans ((K4 17 rfl rfl).trans ((K3 17 rfl rfl).trans
          ((K2 17 rfl rfl rfl).trans c17))))
      · exact (K6 18 rfl rfl rfl).trans ((K5 18 rfl).trans c18)
      · exact (K6 22 rfl rfl rfl).trans ((K5 22 rfl).trans ((K4 22 rfl rfl).trans p22))
      · exact (K6 12 rfl rfl rfl).trans ((K5 12 rfl).trans ((K4 12 rfl rfl).trans ((K3 12 rfl rfl).trans t12)))
      · intro i i6 i15 i16 i17 i18 i20 i21 i22 i12
        rw [k6 i i21 i6 i20, k5 i i6, k4 i i15 i18, k3 i i22 i18, k2 i i12 i22 i20, k1 i i16 i17]

end Found.Pnp1541

#print axioms Found.Pnp1541.skc_run
