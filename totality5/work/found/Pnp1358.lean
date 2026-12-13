/-
  T330 piece 1358. found/Pnp1358 -- reading a source list through the claim table (route (a)-2,
  step (viii), PNP_MAP note 91 progress 51, way (b)): the claim entry of a block, register and window
  segment is read through a pointer (PtrAt, Pnp1343, slot bits ps1) onto D; its flag is removed
  (CPtrAt, Pnp1357), leaving the claimed node number, or the empty field for node 0; that field is
  then the pointer source of the source list (PtrAt again, slot bits ps2) read onto D2. So the node
  of the source list is the claimed last toucher by construction, and no node field in the record
  has to be compared with the claim. CSrcAt places the three gadgets. csrc_run: with L the claim
  entry read, the run ends at e when fixC L gives a field f, with D2 holding the W bits at position
  binV (rA ps2 f), and at Nn when fixC refuses; the supply S is kept, the reader group, P and D are
  empty, and every register outside the reader group, P, D, D2 and S is kept; the step count is two
  pointer read bounds plus |L| + 1).

  PB, CSrcAt; csrc_run.
    * PB, CSrcAt; csrc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1357
import found.Pnp1343

namespace Found.Pnp1358

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1357 (fixC tgtC fldC CPtrAt cptr_run)

/-- The step bound of one pointer read (Pnp1343). -/
def PB (ps p : List Bool) (W : Nat) : Nat :=
  7 * p.length + 2 + ps.length + (21 * W + 3 + 6 * (p.length + ps.length)) +
    (p.length + ps.length + W + 1) + (p.length + 1)

structure CSrcAt (q : List IIns) (o k S G P D D2 m1 m2 e Nn : Nat) (ps1 ps2 : List Bool) : Prop where
  pa : PtrAt q o k S G P D m1 ps1
  cp : CPtrAt q m1 D m2 Nn
  pb : PtrAt q m2 k S G D D2 e ps2

theorem le_cases (a b c : Nat) : a + b <= a + b + c := Nat.le_add_right _ _

/-- Reading a source list through the claim table. -/
theorem csrc_run (xs : List (List Bool)) (q : List IIns) (o k S G P D D2 m1 m2 e Nn : Nat) (ps1 ps2 : List Bool)
    (he : CSrcAt q o k S G P D D2 m1 m2 e Nn ps1 ps2)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false)
    (hD2 : forall j, 1 <= j -> j <= 4 -> Nat.beq D2 (G + j) = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false)
    (hSD : Nat.beq S D = false) (hSD2 : Nat.beq S D2 = false) (hPD : Nat.beq P D = false)
    (hPS : Nat.beq P S = false) (hDD2 : Nat.beq D D2 = false) (hPD2 : Nat.beq P D2 = false)
    (W : Nat) (p acc2 : List Bool) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = p) (hd : x D = []) (hd2 : x D2 = acc2) :
    Exists fun N => Exists fun y =>
      N <= PB ps1 p W + ((rdL xs k (binV (rA ps1 p)) W []).length + 1) +
        PB ps2 (fldC (fixC (rdL xs k (binV (rA ps1 p)) W []))) W /\
      IRuns xs q N o x (tgtC e Nn (fixC (rdL xs k (binV (rA ps1 p)) W []))) y /\
      (forall f, fixC (rdL xs k (binV (rA ps1 p)) W []) = some f ->
        y D2 = rdL xs k (binV (rA ps2 f)) W acc2 /\ y D = [] /\ y P = [] /\ y S = onesL W /\
        y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = []) /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i P = false ->
        Nat.beq i D = false -> Nat.beq i D2 = false -> Nat.beq i S = false -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u4 : 4 <= 4 := Nat.le_refl 4
  -- read the claim entry
  obtain ⟨N1, y1, b1, R1, s1, g1, g2, g3, g4, pP, dD, k1⟩ :=
    ptr_run xs q o k S G P D m1 ps1 he.pa hD hSD hS hP hPD hPS W p [] x h0 h1 h2 h3 h4 hp hd
  -- D2 is kept by the first read
  have y1d2 : y1 D2 = acc2 := by
    rw [k1 D2 hD2 (hcd' D2 D hDD2) (hcd' D2 S hSD2) (hcd' D2 P hPD2)]; exact hd2
  -- remove the flag
  obtain ⟨N2, y2, b2, R2, ok2, k2⟩ := cptr_run xs q m1 D m2 Nn he.cp _ y1 dD
  have kD : forall i, Nat.beq i D = false -> y2 i = y1 i := k2
  cases hf : fixC (rdL xs k (binV (rA ps1 p)) W []) with
  | none =>
    rw [hf] at R2
    refine ⟨N1 + N2, y2, ?_, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, (fun _ h => nomatch h), ?_⟩
    · exact Nat.le_trans (Nat.add_le_add_left b2 N1) (Nat.le_trans (Nat.add_le_add_right b1 _) (le_cases _ _ _))
    · intro i hG hiP hiD _ hiS
      rw [kD i hiD]; exact k1 i hG hiD hiS hiP
  | some f =>
    rw [hf] at R2
    have y2D : y2 D = f := ok2 f hf
    have gD : forall j, 1 <= j -> j <= 4 -> Nat.beq (G + j) D = false := fun j a b => hcd' _ _ (hD j a b)
    have z1 : y2 (G + 1) = [] := by rw [kD _ (gD 1 l1 u1)]; exact g1
    have z2 : y2 (G + 2) = [] := by rw [kD _ (gD 2 l2 u2)]; exact g2
    have z3 : y2 (G + 3) = [] := by rw [kD _ (gD 3 l3 u3)]; exact g3
    have z4 : y2 (G + 4) = [] := by rw [kD _ (gD 4 l4 u4)]; exact g4
    have zS : y2 S = onesL W := by rw [kD S hSD]; exact s1
    have zd2 : y2 D2 = acc2 := by rw [kD D2 (hcd' D2 D hDD2)]; exact y1d2
    -- read the source list through the claimed node
    obtain ⟨N3, y3, b3, R3, s3, w1, w2, w3, w4, dD3, d2, k3⟩ :=
      ptr_run xs q m2 k S G D D2 e ps2 he.pb hD2 hSD2 hS hD hDD2 (hcd' D S hSD) W f acc2 y2 zS z1 z2 z3 z4 y2D zd2
    have yP3 : y3 P = [] := by
      rw [k3 P hP hPD2 hPS hPD, kD P hPD]; exact pP
    refine ⟨N1 + N2 + N3, y3, ?_, iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3,
      (fun f' hf' => by cases hf'; exact ⟨d2, dD3, yP3, s3, w1, w2, w3, w4⟩), ?_⟩
    · exact Nat.add_le_add (Nat.add_le_add b1 b2) b3
    · intro i hG hiP hiD hiD2 hiS
      rw [k3 i hG hiD2 hiS hiD, kD i hiD]; exact k1 i hG hiD hiS hiP

end Found.Pnp1358

#print axioms Found.Pnp1358.le_cases
#print axioms Found.Pnp1358.csrc_run
