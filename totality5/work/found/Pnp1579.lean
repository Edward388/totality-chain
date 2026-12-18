/-
  T330 piece 1579. found/Pnp1579 -- the offset compare on the tape (route (a)-2, PNP_MAP note 91
  progress 214, step (c3)): OffAt q o U1 U2 v c p t e Y Nn is two zero loops of Pow2At (Pnp1536, entered
  at their pop: for every entry of U1 one zero bit on v, then for every entry of U2 one zero bit on c)
  followed by the add-and-compare gadget AddEqZAt (Pnp1404: p := p + v, then the value compare of p
  with c). off_run: from p holding a, v holding b1, c holding b2, U1 and U2 holding lists of length s
  and t empty, the run from o + 1 ends at bsel (eqzB (addL false a (zB s ++ b1)) (zB s ++ b2)) Y Nn with
  t empty, keeping every register other than U1, U2, v, c, p and t. off_true: when it ends at Y the
  offset equation binV a + 2^s binV b1 = 2^s binV b2 holds (hoffc of item_hsrc, Pnp1573).

  OffAt; off_run, off_true.
    * OffAt; off_run, off_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1536
import found.Pnp1404
import found.Pnp1578

namespace Found.Pnp1579

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1179 (pw)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1402 (eqzB)
open Found.Pnp1404 (AddEqZAt)
open Found.Pnp1536 (Pow2At)

structure OffAt (q : List IIns) (o U1 U2 v c p t e Y Nn : Nat) : Prop where
  z1 : Pow2At q o U1 v (o + 5)
  z2 : Pow2At q (o + 4) U2 c (o + 8)
  ad : AddEqZAt q (o + 8) p v t c e Y Nn

theorem off_run (xs : List (List Bool)) (q : List IIns) (o U1 U2 v c p t e Y Nn : Nat)
    (he : OffAt q o U1 U2 v c p t e Y Nn)
    (h1 : Nat.beq U1 v = false) (h2 : Nat.beq v U1 = false) (h3 : Nat.beq U2 c = false) (h4 : Nat.beq c U2 = false)
    (h5 : Nat.beq c U1 = false) (h6 : Nat.beq p U1 = false) (h7 : Nat.beq t U1 = false) (h8 : Nat.beq U2 U1 = false)
    (h9 : Nat.beq U2 v = false) (h10 : Nat.beq v U2 = false) (h11 : Nat.beq p U2 = false) (h12 : Nat.beq t U2 = false)
    (h13 : Nat.beq p c = false) (h14 : Nat.beq t c = false)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false) (hcp : Nat.beq c p = false)
    (hcv : Nat.beq c v = false) (hct : Nat.beq c t = false) (hvc : Nat.beq v c = false)
    (a b1 b2 l1 l2 : List Bool) (x : Nat -> List Bool) (hp : x p = a) (hv : x v = b1) (hc : x c = b2)
    (hU1 : x U1 = l1) (hU2 : x U2 = l2) (ht : x t = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N (o + 1) x (bsel (eqzB (addL false a (zB l1.length ++ b1)) (zB l2.length ++ b2)) Y Nn) y /\
      y t = [] /\
      forall r, Nat.beq r U1 = false -> Nat.beq r v = false -> Nat.beq r U2 = false -> Nat.beq r c = false ->
        Nat.beq r p = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, R1, v1, _, k1⟩ := Found.Pnp1536.zloop_run xs q o U1 v (o + 5) he.z1 h1 h2 l1 b1 x hU1 hv
  have c1 : y1 c = b2 := by rw [k1 c h5 hcv]; exact hc
  have u1 : y1 U2 = l2 := by rw [k1 U2 h8 h9]; exact hU2
  obtain ⟨N2, y2, R2, c2, _, k2⟩ := Found.Pnp1536.zloop_run xs q (o + 4) U2 c (o + 8) he.z2 h3 h4 l2 b2 y1 u1 c1
  have p2 : y2 p = a := by rw [k2 p h11 h13, k1 p h6 hpv]; exact hp
  have v2 : y2 v = zB l1.length ++ b1 := by rw [k2 v h10 hvc]; exact v1
  have t2 : y2 t = [] := by rw [k2 t h12 h14, k1 t h7 htv]; exact ht
  obtain ⟨N3, y3, _, R3, t3, k3⟩ := Found.Pnp1404.addeqz_run xs q (o + 8) p v t c e Y Nn he.ad hpv hvp hpt htp hvt htv
    h13 hcp hcv hct a _ _ y2 p2 v2 t2 c2
  refine ⟨N1 + (N2 + N3), y3, iruns_seq xs q N1 (N2 + N3) _ _ _ _ _ _ R1 (iruns_seq xs q N2 N3 _ _ _ _ _ _ R2 R3), t3, ?_⟩
  intro r r1 r2 r3 r4 r5 r6
  rw [k3 r r5 r2 r6 r4, k2 r r3 r4, k1 r r1 r2]

/-- A passed offset compare gives the offset equation. -/
theorem off_true (s : Nat) (a b1 b2 : List Bool) (h : eqzB (addL false a (zB s ++ b1)) (zB s ++ b2) = true) :
    binV a + pw 2 s * binV b1 = pw 2 s * binV b2 := by
  have t := Found.Pnp1402.eqzB_sound _ _ h
  rw [Found.Pnp1302.binV_addL, Found.Pnp1578.shl_val, Found.Pnp1578.shl_val] at t
  exact t

end Found.Pnp1579

#print axioms Found.Pnp1579.off_run
#print axioms Found.Pnp1579.off_true
