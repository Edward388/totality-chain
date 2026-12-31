/-
  T330 piece 3468. found/Pnp3468 -- chain 3, step 18t-11h-20x(c5d-5d-1): monotonicity of the chain-3 size functions.
  The value bounds of the slot compiler (Pnp3443 WbF, cF, MF, BsF, BpF, TpF; Pnp3450 SB; Pnp3383 gB, sB; Pnp3428 capB;
  Pnp3464 siB) are sums and products of their arguments. Here each is shown monotone in every argument, including the
  gate bound G and the length of the period list ps (gB_mono, sB_mono4, capB_mono4, TC_mono, TpF_mono, BsF_mono,
  BpF_mono, cF_mono, MF_mono, WbF_mono, TB_mono, SB_mono2, siB_mono4). So every condition of vb_toSlotsQ (Pnp3466) holds
  once each parameter is replaced by one common size bound s.
    * gB_mono, sB_mono4, capB_mono4, TC_mono, TpF_mono, BsF_mono, BpF_mono, cF_mono, MF_mono, WbF_mono, TB_mono,
      SB_mono2, siB_mono4.
  CIC dependence: none.
-/
import found.Pnp3466
namespace Found.Pnp3468
set_option autoImplicit false
open Found.Pnp3383 (wB gB sB)
open Found.Pnp3428 (capB)
open Found.Pnp3443 (TpF BsF BpF cF MF WbF wB_mono)
open Found.Pnp3450 (SB TB)
open Found.Pnp3464 (iB siB)
open Found.Pnp3402 (TC)

theorem m6 (a b : Nat) (h : a <= b) : 6 * a + 2 <= 6 * b + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2

theorem gB_mono (G G' : Nat) (h : G <= G') : gB G <= gB G' :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ h) (m6 _ _ h)) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ h) (m6 _ _ h)) 2) (m6 _ _ h))

theorem sB_mono4 (T T' G G' B B' k k' : Nat) (hT : T <= T') (hG : G <= G') (hB : B <= B') (hk : k <= k') :
    sB T G B k <= sB T' G' B' k' := by
  have hw : k * (2 * wB B + 2) + 2 <= k' * (2 * wB B' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (wB_mono B B' hB)) 2)) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ hT) (m6 _ _ hT)) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (gB_mono G G' hG) (gB_mono G G' hG)) 2) hw)

theorem capB_mono4 (T T' G G' B B' K K' Sc Sc' Kw Kw' D D' : Nat) (hT : T <= T') (hG : G <= G') (hB : B <= B')
    (hK : K <= K') (hSc : Sc <= Sc') (hKw : Kw <= Kw') (hD : D <= D') :
    capB T G B K Sc Kw D <= capB T' G' B' K' Sc' Kw' D' := by
  have hs := sB_mono4 T T' G G' B B' K K' hT hG hB hK
  have hx : Sc * (2 * sB T G B K + 2) + 2 <= Sc' * (2 * sB T' G' B' K' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hSc (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) 2)) 2
  have hy : Kw * (2 * wB B + 2) + 2 <= Kw' * (2 * wB B' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hKw (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (wB_mono B B' hB)) 2)) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hx hx) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) (m6 _ _ hD))

theorem TC_mono (D D' R R' : Nat) (ps ps' : List Nat) (hD : D <= D') (hR : R <= R') (hp : ps.length <= ps'.length) :
    TC D R ps <= TC D' R' ps' :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hR 1) hD) hp) 1

theorem TpF_mono (D D' R R' : Nat) (ps ps' : List Nat) (hD : D <= D') (hR : R <= R') (hp : ps.length <= ps'.length) :
    TpF D R ps <= TpF D' R' ps' :=
  Nat.add_le_add (TC_mono D D' R R' ps ps' hD hR hp)
    (Nat.mul_le_mul (Nat.add_le_add_right hR 1) (Nat.add_le_add_right hD 1))

theorem BsF_mono (n n' A A' Z Z' Mx Mx' : Nat) (hn : n <= n') (hA : A <= A') (hZ : Z <= Z') (hM : Mx <= Mx') :
    BsF n A Z Mx <= BsF n' A' Z' Mx' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hZ (Nat.add_le_add_right hA 1)) hn) hM

theorem BpF_mono (n n' A A' Z Z' Mx Mx' : Nat) (hn : n <= n') (hA : A <= A') (hZ : Z <= Z') (hM : Mx <= Mx') :
    BpF n A Z Mx <= BpF n' A' Z' Mx' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hZ (Nat.add_le_add_right hA 1))
    (BsF_mono n n' A A' Z Z' Mx Mx' hn hA hZ hM)) hA

theorem cF_mono (G1 G1' K K' A A' D D' Z Z' n n' Mx Mx' R R' : Nat) (ps ps' : List Nat) (hG : G1 <= G1') (hK : K <= K')
    (hA : A <= A') (hD : D <= D') (hZ : Z <= Z') (hn : n <= n') (hM : Mx <= Mx') (hR : R <= R')
    (hp : ps.length <= ps'.length) : cF G1 K A D Z n Mx R ps <= cF G1' K' A' D' Z' n' Mx' R' ps' := by
  have hZA : Z * (A + 1) <= Z' * (A' + 1) := Nat.mul_le_mul hZ (Nat.add_le_add_right hA 1)
  have hK1 : K + 1 <= K' + 1 := Nat.add_le_add_right hK 1
  exact capB_mono4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TpF_mono D D' R R' ps ps' hD hR hp) hG
    (BpF_mono n n' A A' Z Z' Mx Mx' hn hA hZ hM) (Nat.add_le_add hK1 hA)
    (Nat.add_le_add (Nat.add_le_add hZA hZA) (Nat.add_le_add_right hA 1)) (Nat.add_le_add hK1 hK1)
    (Nat.add_le_add_right hD 1)

theorem MF_mono (G1 G1' A A' D D' Z Z' n n' Mx Mx' R R' P1 P1' : Nat) (ps ps' : List Nat) (hG : G1 <= G1')
    (hA : A <= A') (hD : D <= D') (hZ : Z <= Z') (hn : n <= n') (hM : Mx <= Mx') (hR : R <= R') (hP : P1 <= P1')
    (hp : ps.length <= ps'.length) : MF G1 A D Z n Mx R P1 ps <= MF G1' A' D' Z' n' Mx' R' P1' ps' :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hR 1) (Nat.add_le_add_right hD 1))
    (Nat.add_le_add (BpF_mono n n' A A' Z Z' Mx Mx' hn hA hZ hM)
      (Nat.add_le_add hG (Nat.add_le_add (TpF_mono D D' R R' ps ps' hD hR hp) hP)))

theorem WbF_mono (nt nt' c c' M M' Bs Bs' Ss Ss' : Nat) (hnt : nt <= nt') (hc : c <= c') (hM : M <= M')
    (hB : Bs <= Bs') (hS : Ss <= Ss') : WbF nt c M Bs Ss <= WbF nt' c' M' Bs' Ss' := by
  have h1 : (nt + 1) * (2 * c + 2) + 2 <= (nt' + 1) * (2 * c' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hnt 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 2)) 2
  have h2 : (3 * (6 * M + 2) + 2) <= (3 * (6 * M' + 2) + 2) := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (m6 _ _ hM)) 2
  have h3 : (6 * Bs + 80) + 8 <= (6 * Bs' + 80) + 8 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hB) 80) 8
  exact Nat.add_le_add h1 (Nat.add_le_add hc (Nat.add_le_add h2 (Nat.add_le_add (wB_mono M M' hM)
    (Nat.add_le_add (m6 _ _ hS) h3))))

theorem TB_mono (M M' : Nat) (h : M <= M') : TB M <= TB M' :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ h) (m6 _ _ h)) 2) (m6 _ _ h)

theorem SB_mono2 (M M' K K' : Nat) (hM : M <= M') (hK : K <= K') : SB M K <= SB M' K' :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ hM) (m6 _ _ hM)) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ hM) (m6 _ _ hM)) 2)
      (Nat.add_le_add_right (Nat.mul_le_mul hK (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (TB_mono M M' hM)) 2)) 2))

theorem siB_mono4 (T T' G G' B B' k k' : Nat) (hT : T <= T') (hG : G <= G') (hB : B <= B') (hk : k <= k') :
    siB T G B k <= siB T' G' B' k' := by
  have hw : k * (2 * iB B + 2) + 2 <= k' * (2 * iB B' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hk (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Found.Pnp3466.iB_mono B B' hB)) 2)) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (m6 _ _ hT) (m6 _ _ hT)) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (gB_mono G G' hG) (gB_mono G G' hG)) 2) hw)

end Found.Pnp3468

#print axioms Found.Pnp3468.m6
#print axioms Found.Pnp3468.gB_mono
#print axioms Found.Pnp3468.sB_mono4
#print axioms Found.Pnp3468.capB_mono4
#print axioms Found.Pnp3468.TC_mono
#print axioms Found.Pnp3468.TpF_mono
#print axioms Found.Pnp3468.BsF_mono
#print axioms Found.Pnp3468.BpF_mono
#print axioms Found.Pnp3468.cF_mono
#print axioms Found.Pnp3468.MF_mono
#print axioms Found.Pnp3468.WbF_mono
#print axioms Found.Pnp3468.TB_mono
#print axioms Found.Pnp3468.SB_mono2
#print axioms Found.Pnp3468.siB_mono4
