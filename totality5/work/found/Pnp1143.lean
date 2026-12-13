/-
  T330 piece 1143. found/Pnp1143 -- the format test of a good record with a potential bound
  (route (a)-2, PNP_MAP note 91 (a): Pnp1037 outchk_okB and fbody_okB with the potential
  6 ones of the position register of Pnp1142; the pair test costs at most 20 plus the drop of the
  potential and a good record at most cP w = 7 w + 2 + (w + 1) 12 + 20 plus the drop, with no bound
  on the position and no INC cost c).

  cP, ocP, fP: the bound and the arithmetic. outchk_okP, fbody_okP.
    * cP, ocP, fP, outchk_okP, fbody_okP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1037
import found.Pnp1142

namespace Found.Pnp1143

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp779 (binV_inc Keep lead)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (trs)
open Found.Pnp850 (dup_run)
open Found.Pnp946 (OutChkAt okP keep_tr)
open Found.Pnp948 (FmtBodyAt Dst FInv RecG)
open Found.Pnp949 (BadRec Pres rec_dec)
open Found.Pnp819 (ones ones_inc)
open Found.Pnp1142 (incP pot2)

def cP (w : Nat) : Nat := 7 * w + 2 + (w + 1) * 12 + 20

theorem ocP (N1 N3 o0 o1 o3 : Nat) (b1 : N1 + o1 <= 9 + o0) (b3 : N3 + o3 <= 9 + o1) : 1 + N1 + 1 + N3 + o3 <= 20 + o0 := by
  have p := pot2 N1 N3 9 9 o0 o1 o3 b1 b3
  rw [show 1 + N1 + 1 + N3 + o3 = 2 + (N1 + N3 + o3) by lib_nat, show 20 + o0 = 2 + (9 + 9 + o0) by lib_nat]
  exact Nat.add_le_add_left p 2

theorem fP (w N2 N3 o0 o2 o3 : Nat) (b2 : N2 + o2 <= (w + 1) * 12 + o0) (b3 : N3 + o3 <= 20 + o2) :
    7 * w + 2 + N2 + N3 + o3 <= cP w + o0 := by
  have p := pot2 N2 N3 ((w + 1) * 12) 20 o0 o2 o3 b2 b3
  rw [show 7 * w + 2 + N2 + N3 + o3 = 7 * w + 2 + (N2 + N3 + o3) by lib_nat,
    show cP w + o0 = 7 * w + 2 + ((w + 1) * 12 + 20 + o0) by unfold cP; lib_nat]
  exact Nat.add_le_add_left p _

theorem outchk_okP (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (a b : Bool) (hok : okP a b = true)
    (ha : strAt xs k p = some a) (hb : strAt xs k (p + 1) = some b) (x : Nat -> List Bool)
    (hx : binV (x i) = p) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 20 + 6 * ones (x i) /\ IRuns xs q N o x (o + 24) y /\ binV (y i) = p + 2 /\
      y t = [] /\ Keep i t x y := by
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  cases a with
  | false =>
    cases b with
    | true => exact Bool.noConfusion hok
    | false =>
      obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q (o + 1) i t h.incF hit (x i) x rfl ht
      have r2 := irun1_rdx xs q (o + 8) k i Bad (o + 17) Bad h.r8 y1
      rw [a1, binV_inc, hx, hb] at r2
      obtain ⟨N3, y3, b3, R3, a3, t3, k3⟩ := iinc_run xs q (o + 17) i t h.inc2 hit (y1 i) y1 rfl t1
      refine ⟨1 + N1 + 1 + N3, y3, ocP N1 N3 (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y3 i)) (by rw [a1]; exact incP N1 _ _ _ b1 (ones_inc (x i))) (by rw [a3]; exact incP N3 _ _ _ b3 (ones_inc (y1 i))), ?_,
        by rw [a3, binV_inc, a1, binV_inc, hx], t3, keep_tr i t x y1 y3 k1 k3⟩
      exact iruns_seq xs q _ _ _ _ _ x y1 y3 (iruns_seq xs q _ 1 _ _ _ x y1 y1
        (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2) R3
  | true =>
    obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q (o + 9) i t h.incT hit (x i) x rfl ht
    have r2 := irun1_rdx xs q (o + 16) k i Bad (o + 17) (o + 17) h.r16 y1
    have r2' : IRuns xs q 1 (o + 16) y1 (o + 17) y1 := by
      rw [a1, binV_inc, hx, hb] at r2
      cases b <;> exact r2
    obtain ⟨N3, y3, b3, R3, a3, t3, k3⟩ := iinc_run xs q (o + 17) i t h.inc2 hit (y1 i) y1 rfl t1
    refine ⟨1 + N1 + 1 + N3, y3, ocP N1 N3 (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y3 i)) (by rw [a1]; exact incP N1 _ _ _ b1 (ones_inc (x i))) (by rw [a3]; exact incP N3 _ _ _ b3 (ones_inc (y1 i))), ?_,
      by rw [a3, binV_inc, a1, binV_inc, hx], t3, keep_tr i t x y1 y3 k1 k3⟩
    exact iruns_seq xs q _ _ _ _ _ x y1 y3 (iruns_seq xs q _ 1 _ _ _ x y1 y1
      (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2') R3

theorem fbody_okP (xs : List (List Bool)) (q : List IIns) (o k i t W a c' Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c' Bad) (D : Dst i t W a c') (x : Nat -> List Bool)
    (hI' : FInv i t W a c' w s x) (hG : RecG xs k w s) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= cP w + 6 * ones (x i) /\ IRuns xs q N o x (o + 50) y /\ FInv i t W a c' w (s + 1) y /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> Nat.beq r c' = false ->
        y r = x r := by
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI'
  obtain ⟨⟨n, m, hnm, ho, hz⟩, ⟨pa, pb, hpa, hpb, hok⟩⟩ := hG
  obtain ⟨y1, R1, a1, W1, c1, k1⟩ := dup_run xs q o a W c' h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs (n + m) := by rw [W1, hW, Found.Pnp785.app_nil', hnm]
  obtain ⟨N2, y2, b2, R2, i2, t2, W2, k2⟩ := Found.Pnp1142.ones_okP xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3
    m n (s * (w + 2)) y1 (by rw [y1i, hx]) (by rw [y1t, ht]) y1W ho hz

  have p2 : binV (y2 i) = s * (w + 2) + w := by rw [i2, Nat.add_assoc, hnm]
  have hpa' : strAt xs k (s * (w + 2) + w) = some pa := hpa
  obtain ⟨N3, y3, b3, R3, i3, t3, k3⟩ := outchk_okP xs q (o + 26) k i t Bad h.oc D.d3.it (s * (w + 2) + w)
    pa pb hok hpa' hpb y2 p2 t2
  have e49 : o + 26 + 24 = o + 50 := by rw [Nat.add_assoc]
  refine ⟨7 * w + 2 + N2 + N3, y3, fP w N2 N3 _ _ _ (by rw [hnm, y1i] at b2; exact b2) b3, ?_,
    ⟨?_, t3, ?_, ?_, ?_⟩, ?_⟩
  · rw [← e49]
    exact iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3
  · rw [i3, Nat.succ_mul]; exact Nat.add_assoc _ _ _
  · rw [k3 W D.d3.Wi D.d3.Wt]; exact W2
  · rw [k3 a D.ai D.aT, k2 a D.ai D.aT D.aW]; exact a1
  · rw [k3 c' D.ci D.ct, k2 c' D.ci D.ct D.cW]; exact c1
  · intro r ri rt rW rc
    rw [k3 r ri rt, k2 r ri rt rW]
    cases e : Nat.beq r a with
    | false => exact k1 r e rW rc
    | true =>
      have er : r = a := Nat.eq_of_beq_eq_true e
      rw [er, a1, ha]

end Found.Pnp1143

#print axioms Found.Pnp1143.ocP
#print axioms Found.Pnp1143.fP
#print axioms Found.Pnp1143.outchk_okP
#print axioms Found.Pnp1143.fbody_okP
