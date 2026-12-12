/-
  T330 piece 1037. found/Pnp1037 -- the format test of one record within a step bound (route (a)-2,
  route R1, the time count (viii): the pair test of Pnp946 within 2 c + 2 steps and the record
  body of Pnp948 and Pnp949 within cF w c = 7 w + 2 + (w + 1) (c + 3) + (2 c + 2) steps, accepting
  or rejecting, when every INC below P costs at most c and the record ends by P).

  outchk_okB, outchk_badB: Pnp946 with the bound. fbody_okB, fbody_badB, fbody_rejB: Pnp948 and
  Pnp949 with the bound cF.
    * cF; oc_ar, rec_end, outchk_okB, outchk_badB, fbody_okB, fbody_badB, fbody_rejB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1036
import found.Pnp949

namespace Found.Pnp1037

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp779 (binV_inc Keep lead)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (trs)
open Found.Pnp850 (dup_run)
open Found.Pnp946 (OutChkAt okP keep_tr)
open Found.Pnp948 (FmtBodyAt Dst FInv RecG)
open Found.Pnp949 (BadRec Pres rec_dec)

def cF (w c : Nat) : Nat := 7 * w + 2 + (w + 1) * (c + 3) + (2 * c + 2)

theorem oc_ar (N1 N3 c : Nat) (h1 : N1 <= c) (h3 : N3 <= c) : 1 + N1 + 1 + N3 <= 2 * c + 2 :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h1 1) 1) h3) (Nat.le_of_eq (by lib_nat))

theorem rec_end (s w : Nat) : (s + 1) * (w + 2) = s * (w + 2) + w + 2 := by lib_nat

section
variable (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
include hI

theorem outchk_okB (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (a b : Bool) (hok : okP a b = true)
    (ha : strAt xs k p = some a) (hb : strAt xs k (p + 1) = some b) (x : Nat -> List Bool)
    (hx : binV (x i) = p) (ht : x t = []) (hp : p + 2 <= P) :
    Exists fun N => Exists fun y => N <= 2 * c + 2 /\ IRuns xs q N o x (o + 24) y /\ binV (y i) = p + 2 /\
      y t = [] /\ Keep i t x y := by
  have l0 : binV (x i) < P := by rw [hx]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_succ _)) hp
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
      have l1 : binV (y1 i) < P := by rw [a1, binV_inc, hx]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hp
      refine ⟨1 + N1 + 1 + N3, y3, oc_ar N1 N3 c (Nat.le_trans b1 (hI _ l0)) (Nat.le_trans b3 (hI _ l1)), ?_,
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
    have l1 : binV (y1 i) < P := by rw [a1, binV_inc, hx]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hp
    refine ⟨1 + N1 + 1 + N3, y3, oc_ar N1 N3 c (Nat.le_trans b1 (hI _ l0)) (Nat.le_trans b3 (hI _ l1)), ?_,
      by rw [a3, binV_inc, a1, binV_inc, hx], t3, keep_tr i t x y1 y3 k1 k3⟩
    exact iruns_seq xs q _ _ _ _ _ x y1 y3 (iruns_seq xs q _ 1 _ _ _ x y1 y1
      (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2') R3

theorem outchk_badB (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (ha : strAt xs k p = some false) (hb : strAt xs k (p + 1) = some true)
    (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = []) (hp : p + 2 <= P) :
    Exists fun N => Exists fun y => N <= 2 * c + 2 /\ IRuns xs q N o x Bad y := by
  have l0 : binV (x i) < P := by rw [hx]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_succ _)) hp
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  obtain ⟨N1, y1, b1, R1, a1, _, _⟩ := iinc_run xs q (o + 1) i t h.incF hit (x i) x rfl ht
  have r2 := irun1_rdx xs q (o + 8) k i Bad (o + 17) Bad h.r8 y1
  rw [a1, binV_inc, hx, hb] at r2
  exact ⟨1 + N1 + 1, y1, Nat.le_trans (Nat.le_add_right _ 0) (oc_ar N1 0 c (Nat.le_trans b1 (hI _ l0)) (Nat.zero_le c)),
    iruns_seq xs q _ 1 _ _ _ x y1 y1 (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2⟩

theorem fbody_okB (xs : List (List Bool)) (q : List IIns) (o k i t W a c' Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c' Bad) (D : Dst i t W a c') (x : Nat -> List Bool)
    (hI' : FInv i t W a c' w s x) (hG : RecG xs k w s) (hp : (s + 1) * (w + 2) <= P) :
    Exists fun N => Exists fun y => N <= cF w c /\ IRuns xs q N o x (o + 50) y /\ FInv i t W a c' w (s + 1) y /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> Nat.beq r c' = false ->
        y r = x r := by
  rw [rec_end] at hp
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI'
  obtain ⟨⟨n, m, hnm, ho, hz⟩, ⟨pa, pb, hpa, hpb, hok⟩⟩ := hG
  obtain ⟨y1, R1, a1, W1, c1, k1⟩ := dup_run xs q o a W c' h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs (n + m) := by rw [W1, hW, Found.Pnp785.app_nil', hnm]
  obtain ⟨N2, y2, b2, R2, i2, t2, W2, k2⟩ := Found.Pnp1036.ones_okB xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI
    m n (s * (w + 2)) y1 (by rw [y1i, hx]) (by rw [y1t, ht]) y1W ho hz
    (by rw [Nat.add_assoc, hnm]; exact Nat.le_trans (Nat.le_add_right _ 2) hp)
  have p2 : binV (y2 i) = s * (w + 2) + w := by rw [i2, Nat.add_assoc, hnm]
  have hpa' : strAt xs k (s * (w + 2) + w) = some pa := hpa
  obtain ⟨N3, y3, b3, R3, i3, t3, k3⟩ := outchk_okB P c hI xs q (o + 26) k i t Bad h.oc D.d3.it (s * (w + 2) + w)
    pa pb hok hpa' hpb y2 p2 t2 hp
  have e49 : o + 26 + 24 = o + 50 := by rw [Nat.add_assoc]
  refine ⟨7 * w + 2 + N2 + N3, y3, Nat.add_le_add (Nat.add_le_add_left (by rw [hnm] at b2; exact b2) _) b3, ?_,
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

theorem fbody_badB (xs : List (List Bool)) (q : List IIns) (o k i t W a c' Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c' Bad) (D : Dst i t W a c') (x : Nat -> List Bool)
    (hI' : FInv i t W a c' w s x) (hB : BadRec xs k w s) (hp : (s + 1) * (w + 2) <= P) :
    Exists fun N => Exists fun y => N <= cF w c /\ IRuns xs q N o x Bad y := by
  rw [rec_end] at hp
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI'
  obtain ⟨y1, R1, _, W1, _, k1⟩ := dup_run xs q o a W c' h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs w := by rw [W1, hW, Found.Pnp785.app_nil']
  cases hB with
  | inl hF =>
    obtain ⟨d, e, s', hs, h1, h2, h3, h4⟩ := hF
    have hde : d + 1 + e <= w := by
      have e1 : d + (e + 2 + s') = (d + 1 + e) + (s' + 1) := by lib_nat
      rw [e1] at hs
      rw [← hs]; exact Nat.le_add_right _ _
    have e2 : s * (w + 2) + d + 1 + e = s * (w + 2) + (d + 1 + e) := by lib_nat
    have e3 : d + e + 2 = (d + 1 + e) + 1 := by lib_nat
    obtain ⟨N2, y2, b2, R2⟩ := Found.Pnp1036.fld_badB xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI e s' d
      (s * (w + 2)) y1 (by rw [y1i, hx]) (by rw [y1t, ht]) (by rw [y1W, hs]) h1 h2 h3 h4
      (by rw [e2]; exact Nat.le_trans (Nat.add_le_add_left hde _) (Nat.le_trans (Nat.le_add_right _ 2) hp))
    refine ⟨7 * w + 2 + N2, y2, ?_, iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2⟩
    refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans b2 (Nat.mul_le_mul_right _ ?_)) _) (Nat.le_add_right _ _)
    rw [e3]
    exact Nat.add_le_add_right hde 1
  | inr hP =>
    obtain ⟨⟨n, m, hnm, ho, hz⟩, h0, h1⟩ := hP
    obtain ⟨N2, y2, b2, R2, i2, t2, _, _⟩ := Found.Pnp1036.ones_okB xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI
      m n (s * (w + 2)) y1 (by rw [y1i, hx]) (by rw [y1t, ht]) (by rw [y1W, hnm]) ho hz
      (by rw [Nat.add_assoc, hnm]; exact Nat.le_trans (Nat.le_add_right _ 2) hp)
    have p2 : binV (y2 i) = s * (w + 2) + w := by rw [i2, Nat.add_assoc, hnm]
    obtain ⟨N3, y3, b3, R3⟩ := outchk_badB P c hI xs q (o + 26) k i t Bad h.oc D.d3.it (s * (w + 2) + w) h0 h1 y2 p2 t2 hp
    exact ⟨7 * w + 2 + N2 + N3, y3, Nat.add_le_add (Nat.add_le_add_left (by rw [hnm] at b2; exact b2) _) b3,
      iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3⟩

theorem fbody_rejB (xs : List (List Bool)) (q : List IIns) (o k i t W a c' Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c' Bad) (D : Dst i t W a c') (x : Nat -> List Bool)
    (hI' : FInv i t W a c' w s x) (hP : Pres xs k (s * (w + 2)) (w + 2)) (hn : RecG xs k w s -> False)
    (hp : (s + 1) * (w + 2) <= P) :
    Exists fun N => Exists fun y => N <= cF w c /\ IRuns xs q N o x Bad y := by
  cases rec_dec xs k w s hP with
  | inl hG => exact absurd hG hn
  | inr hB => exact fbody_badB P c hI xs q o k i t W a c' Bad w s h D x hI' hB hp

end

end Found.Pnp1037

#print axioms Found.Pnp1037.oc_ar
#print axioms Found.Pnp1037.rec_end
#print axioms Found.Pnp1037.outchk_okB
#print axioms Found.Pnp1037.outchk_badB
#print axioms Found.Pnp1037.fbody_okB
#print axioms Found.Pnp1037.fbody_badB
#print axioms Found.Pnp1037.fbody_rejB
