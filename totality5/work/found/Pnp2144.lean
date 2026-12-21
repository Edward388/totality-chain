/-
  T330 piece 2144. found/Pnp2144 -- the body of the outer cone loop (route (a)-2, concrete checker H10 step
  (v), part (E6) F5 (d)). upM asks of each number n of the test name: n = j, or n is not in J and some later
  number v not in J has n among its predecessors. OBAt lays out the body: compare n with the branch number j
  (EqCpAt; equal goes to Yes), run the J test on n (in J goes to No), then the inner search loop (AnyAt,
  Pnp2142) whose body is the J test and the predecessor test on the later number (in_run, Pnp2143). ob_run:
  the run ends at tB (beq n j || (!J n && anyB (fun v => !J v && memB n (pr v)) rest)) Yes No, every register
  is as it was, within obB steps whenever the remaining count is at most Mx. anyBd_mono: the inner bound
  grows with the count.

  anyBd_mono, HOut, OBAt, obB, ob_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2142
import found.Pnp2143

namespace Found.Pnp2144

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1287 (prP)
open Found.Pnp1471 (Cof)
open Found.Pnp1466 (jAny)
open Found.Pnp1777 (jOff)
open Found.Pnp2107 (memB anyB)
open Found.Pnp2114 (Pos)
open Found.Pnp2115 (decNs2)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB)
open Found.Pnp2134 (JTestAt JTDis jtB jtest_run)
open Found.Pnp2136 (EqCpAt eq_id)
open Found.Pnp2137 (CDis)
open Found.Pnp2139 (PrAt prB)
open Found.Pnp2142 (AnyAt anyBd any_run)
open Found.Pnp2143 (in_run)

theorem anyBd_mono (B M M' Kb : Nat) (h : M <= M') : anyBd B M Kb <= anyBd B M' Kb := by
  unfold anyBd
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 h) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1)
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right h 1) (B + 1)) (B + 1)))) _

/-- The registers the inner loop leaves alone lie outside the block H + 1, ..., H + 4. -/
structure HOut (H G Z D Cc P T Sw S Nj Pt X0 : Nat) : Prop where
  z : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (H + j) = false
  d : forall j, 1 <= j -> j <= 4 -> Nat.beq D (H + j) = false
  cc : forall j, 1 <= j -> j <= 4 -> Nat.beq Cc (H + j) = false
  p : forall j, 1 <= j -> j <= 4 -> Nat.beq P (H + j) = false
  t : forall j, 1 <= j -> j <= 4 -> Nat.beq T (H + j) = false
  sw : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (H + j) = false
  s : forall j, 1 <= j -> j <= 4 -> Nat.beq S (H + j) = false
  nj : forall j, 1 <= j -> j <= 4 -> Nat.beq Nj (H + j) = false
  pt : forall j, 1 <= j -> j <= 4 -> Nat.beq Pt (H + j) = false
  x0 : forall j, 1 <= j -> j <= 4 -> Nat.beq X0 (H + j) = false
  g : forall a, 1 <= a -> a <= 4 -> forall j, 1 <= j -> j <= 4 -> Nat.beq (G + a) (H + j) = false

/-- The layout of the outer body: from o, exits Yes and No. -/
def OBAt (q : List IIns) (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No : Nat) (a : Nat -> Nat -> Nat)
    (Wps : Nat -> List Bool) : Prop :=
  Exists fun m0 => Exists fun p1 => Exists fun p2 => Exists fun p3 => Exists fun oBi => Exists fun oCi => Exists fun Ei =>
  Exists fun OutI => Exists fun nx => Exists fun a2 => Exists fun hit => Exists fun F0 => Exists fun h1 => Exists fun h2 =>
  Exists fun f1 => Exists fun f2 => Exists fun c1 => Exists fun c2 => Exists fun e1 => Exists fun e2 => Exists fun g1 =>
  Exists fun g2 => Exists fun nx' => Exists fun a2' => Exists fun hit' => Exists fun F0' => Exists fun h1' => Exists fun h2' =>
  Exists fun f1' => Exists fun f2' => Exists fun oH => Exists fun mm => Exists fun hy => Exists fun hn =>
    EqCpAt q o X0 Jr (G + 1) (G + 4) (G + 2) m0 Yes p1 /\
    JTestAt q p1 k Sw G D X0 Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 No p2 /\
    AnyAt q p2 k2 pp C H c1 c2 oBi oCi Ei OutI e1 e2 g1 g2 Yes No /\
    JTestAt q oBi k Sw G D (H + 3) Cc Z Pt Nj nx' a2' hit' F0' h1' h2' f1' f2' oCi p3 /\
    PrAt q p3 k S G (H + 3) X0 D P T Z oH mm hy hn K OutI oCi a Wps

def obB (B LJ W Lp nJ L K Mx : Nat) : Nat :=
  18 * (B + LJ) + 12 + (jtB W Lp B nJ + anyBd B Mx (jtB W Lp B nJ + prB B B W L K))

theorem ob_run (xs : List (List Bool)) (q : List IIns) (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No : Nat)
    (a : Nat -> Nat -> Nat) (Wps : Nat -> List Bool) (he : OBAt q o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No a Wps)
    (dj0 : JTDis G Sw D X0 Cc Z Pt Nj) (dj1 : JTDis G Sw D (H + 3) Cc Z Pt Nj) (dp : CDis G S (H + 3) X0 D P T)
    (ho : HOut H G Z D Cc P T Sw S Nj Pt X0) (gZ : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false)
    (ZV : Nat.beq Z (H + 3) = false) (gJ : forall j, 1 <= j -> j <= 4 -> Nat.beq Jr (G + j) = false) (XJ : Nat.beq X0 Jr = false)
    (hp : forall j, 1 <= j -> j <= 4 -> Nat.beq pp (H + j) = false)
    (hc : forall j, 1 <= j -> j <= 4 -> Nat.beq C (H + j) = false) (hpC : Nat.beq pp C = false)
    (Pv W nJ Lp B LJ L Mx M : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L) (z lp : List Bool) (x : Nat -> List Bool)
    (hZ : x Z = []) (hD : x D = []) (hC : x Cc = []) (hP0 : x P = []) (hT0 : x T = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = [])
    (x1 : x (H + 1) = []) (x2 : x (H + 2) = []) (x3 : x (H + 3) = []) (x4 : x (H + 4) = [])
    (hSw : x Sw = onesL W) (hS : x S = onesL W) (hN : x Nj = onesL nJ) (hPt : binV (x Pt) = Pv)
    (hLp : (x Pt).length + nJ * W <= Lp) (hXB : (x X0).length <= B) (hLJ : (x Jr).length <= LJ)
    (hpp : x pp = lp) (hP : Pos xs k2 (binV lp) z) (hB : lp.length + z.length <= B) (hCM : x C = onesL M) (hM : M <= Mx) :
    Exists fun N => Exists fun y => N <= obB B LJ W Lp nJ L K Mx /\
      IRuns xs q N o x (tB (Nat.beq (binV (x X0)) (binV (x Jr)) || (!(jOff (jAny xs k Pv W nJ) (binV (x X0))) &&
        anyB (fun v => !(jOff (jAny xs k Pv W nJ) v) && memB (binV (x X0)) (prP K (Cof xs k W W Wps) v)) (decNs2 M z).1))
        Yes No) y /\ forall i, y i = x i := by
  obtain ⟨m0, p1, p2, p3, oBi, oCi, Ei, OutI, nx, a2, hit, F0, h1, h2, f1, f2, c1, c2, e1, e2, gg1, gg2, nx', a2', hit', F0',
    h1', h2', f1', f2', oH, mm, hy, hn, heq, hj0, han, hj1, hpr⟩ := he
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g12 : Nat.beq (G + 1) (G + 4) = false := hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl))
  have g1t : Nat.beq (G + 1) (G + 2) = false := hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))
  have g2t : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  have bd : forall N0 N1 N2, N0 <= 18 * (B + LJ) + 12 -> N1 <= jtB W Lp B nJ ->
      N2 <= anyBd B Mx (jtB W Lp B nJ + prB B B W L K) -> N0 + (N1 + N2) <= obB B LJ W Lp nJ L K Mx :=
    fun _ _ _ a0 a1 a2 => Nat.add_le_add a0 (Nat.add_le_add a1 a2)
  obtain ⟨N0, y0, b0, R0, e0⟩ := eq_id xs q o X0 Jr (G + 1) (G + 4) (G + 2) m0 Yes p1 heq XJ (dj0.j.gX 1 l1 l4) (dj0.j.gX 4 l4 u4)
    (dj0.j.gX 2 l2 u2) (gJ 1 l1 l4) (gJ 4 l4 u4) (gJ 2 l2 u2) g12 g1t g2t x g1 g4 g2
  have b0' : N0 <= 18 * (B + LJ) + 12 := Nat.le_trans b0 (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.add_le_add hXB hLJ)) 12)
  cases hq : Nat.beq (binV (x X0)) (binV (x Jr)) with
  | true =>
    rw [hq] at R0
    exact ⟨N0 + (0 + 0), y0, bd N0 0 0 b0' (Nat.zero_le _) (Nat.zero_le _), R0, e0⟩
  | false =>
    rw [hq] at R0
    obtain ⟨N1, y1, b1, R1, e1'⟩ := jtest_run xs q p1 k Sw G D X0 Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 No p2 hj0 dj0 Pv W nJ Lp B y0
      (by rw [e0]; exact hZ) (by rw [e0]; exact hD) (by rw [e0]; exact hC) (by rw [e0]; exact g1) (by rw [e0]; exact g2)
      (by rw [e0]; exact g3) (by rw [e0]; exact g4) (by rw [e0]; exact hSw) (by rw [e0]; exact hN) (by rw [e0]; exact hPt)
      (by rw [e0]; exact hLp) (by rw [e0]; exact hXB)
    rw [e0 X0] at R1
    have R01 := iruns_seq xs q N0 N1 _ _ _ _ _ _ R0 R1
    have ex1 : forall i, y1 i = x i := fun i => by rw [e1' i, e0 i]
    cases hJ : jOff (jAny xs k Pv W nJ) (binV (x X0)) with
    | true =>
      rw [hJ] at R01
      exact ⟨N0 + (N1 + 0), y1, bd N0 N1 0 b0' b1 (Nat.zero_le _), R01, ex1⟩
    | false =>
      rw [hJ] at R01
      let h : Nat -> Bool := fun v => !(jOff (jAny xs k Pv W nJ) v) && memB (binV (x X0)) (prP K (Cof xs k W W Wps) v)
      have hb : forall y : Nat -> List Bool, (forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false ->
          Nat.beq i (H + 3) = false -> Nat.beq i (H + 4) = false -> y i = y1 i) -> y (H + 4) = [] -> (y (H + 3)).length <= B ->
          Exists fun N => Exists fun y' => N <= jtB W Lp B nJ + prB B B W L K /\
            IRuns xs q N oBi y (tB (!(h (binV (y (H + 3))))) oCi OutI) y' /\ forall i, y' i = y i := by
        intro y fy y4 yl
        have fr : forall R, (forall j, 1 <= j -> j <= 4 -> Nat.beq R (H + j) = false) -> y R = x R := fun R hR => by
          rw [fy R (hR 1 l1 l4) (hR 2 l2 u2) (hR 3 l3 u3) (hR 4 l4 u4)]; exact ex1 R
        have fg : forall a', 1 <= a' -> a' <= 4 -> y (G + a') = x (G + a') := fun a' la ua => fr (G + a') (ho.g a' la ua)
        have r := in_run xs q oBi k Sw G D (H + 3) Cc Z Pt Nj nx' a2' hit' F0' h1' h2' f1' f2' oCi p3 hj1 dj1 S X0 P T oH mm hy hn K
          OutI a Wps hpr dp gZ ZV Pv W nJ Lp B B B L hL y
          (by rw [fr Z ho.z]; exact hZ) (by rw [fr D ho.d]; exact hD) (by rw [fr Cc ho.cc]; exact hC) (by rw [fr P ho.p]; exact hP0)
          (by rw [fr T ho.t]; exact hT0) (by rw [fg 1 l1 l4]; exact g1) (by rw [fg 2 l2 u2]; exact g2) (by rw [fg 3 l3 u3]; exact g3)
          (by rw [fg 4 l4 u4]; exact g4) (by rw [fr Sw ho.sw]; exact hSw) (by rw [fr S ho.s]; exact hS) (by rw [fr Nj ho.nj]; exact hN)
          (by rw [fr Pt ho.pt]; exact hPt) (by rw [fr Pt ho.pt]; exact hLp) yl yl (by rw [fr X0 ho.x0]; exact hXB)
        rw [fr X0 ho.x0] at r
        exact r
      obtain ⟨N2, y2, b2, R2, e2'⟩ := any_run xs q p2 k2 pp C H c1 c2 oBi oCi Ei OutI e1 e2 gg1 gg2 Yes No han hp hc hpC h
        (jtB W Lp B nJ + prB B B W L K) B M z lp y1 hb (by rw [ex1]; exact hpp) hP hB (by rw [ex1]; exact hCM)
        (by rw [ex1]; exact x1) (by rw [ex1]; exact x2) (by rw [ex1]; exact x3) (by rw [ex1]; exact x4)
      exact ⟨N0 + N1 + N2, y2, by rw [Nat.add_assoc]; exact bd N0 N1 N2 b0' b1 (Nat.le_trans b2 (anyBd_mono B M Mx _ hM)),
        iruns_seq xs q (N0 + N1) N2 _ _ _ _ _ _ R01 R2, fun i => by rw [e2' i, ex1 i]⟩

end Found.Pnp2144

#print axioms Found.Pnp2144.anyBd_mono
#print axioms Found.Pnp2144.ob_run
