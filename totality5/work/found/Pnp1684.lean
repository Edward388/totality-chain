/-
  T330 piece 1684. found/Pnp1684 -- the honest cells of one item (route (a)-2, PNP_MAP note 91
  progress 333, completeness step H6p): HonI (Pnp1650) of an item holds when its block number and
  predecessor cells are bitsW W (u + 1) and bitsW W u, its pc cell matches the pc table and is at most
  the program length, the end pc cell is the true end pc, every record i < T has the reads and checks
  of allA_of (Pnp1677), and every register r < T has the readout reads and conditions of coRd_place
  and okOC_place (Pnp1683) (honI_item). This collects honI_of (Pnp1656) with the record and readout
  pieces.

  honI_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1650
import found.Pnp1656
import found.Pnp1677
import found.Pnp1683

namespace Found.Pnp1684

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (okCP)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (okRC lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)

theorem honI_item (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) (u : Nat) (hu : u + 1 < pw 2 W)
    (hj : fN xs k Q W 0 = bitsW W (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW W (u + 1)))) W [] = bitsW W u)
    (hpc : rdL xs k (binV (rA ps (bitsW W u))) W [] = fN xs k (Q + 1 * W) W 0)
    (hle : binV (fN xs k (Q + 1 * W) W 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) = Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (recs : List (List Bool)) (F0 F1 s0 s1 h0v h1v hiv lowv lbv : Nat -> List Bool)
    (HR : forall i, i < T ->
      rdL xs k (binV (rA (C0 i) (fN xs k Q W 0))) W [] = F0 i /\ rdL xs k (binV (rA (C1 i) (fN xs k Q W 0))) W [] = F1 i /\
      fixC (F0 i) = some (s0 i) /\ fixC (F1 i) = some (s1 i) /\
      rdL xs k (binV (rA (Hh i) (s0 i))) W [] = h0v i /\ rdL xs k (binV (rA (Hh i) (s1 i))) W [] = h1v i /\
      rdL xs k (binV (rA (P1 i) (fN xs k Q W 0))) W [] = hiv i /\
      rdL xs k (binV (rA (K0 i) (fN xs k Q W 0))) s [] = lowv i /\
      rdL xs k (binV (rA (P2 i) (fN xs k Q W 0))) W [] = lbv i /\
      (forall j, j < 8 -> fN xs k (itemP Q W + 8 * W * i) W j = nthL recs (8 * i + j)) /\
      RecOk (F0 i) (F1 i) (h0v i) (hiv i) (h1v i) (lowv i) (lbv i) (fun j => nthL recs (8 * i + j)) /\
      okRC xs k W (C0 i) (C1 i) (Ps i) (fN xs k Q W 0) = true)
    (oo ff : Nat -> List Bool)
    (HO : forall r, r < T ->
      rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = oo r /\
      rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = ff r /\
      binV (ff r) = binV (rdL xs k (binV (rA (Q0 r) (fN xs k Q W 0))) s []) /\
      (forall v, rdL xs k (binV (rA (Cl r) (fN xs k Q W 0))) W [] = false :: v \/
        Exists fun L => rdL xs k (binV (rA (Cl r) (fN xs k Q W 0))) W [] = true :: L /\
          binV (oo r) + pw 2 s * binV (rdL xs k (binV (rA (Q1 r) L)) W []) =
            pw 2 s * binV (rdL xs k (binV (rA (Q1 r) (fN xs k Q W 0))) W [])) /\
      Exists fun u0 : List Bool => Exists fun l0 : List (Option Bool) => Exists fun lo : List (Option Bool) =>
        rdL xs k (binV (rA (psO r) (fN xs k Q W 0))) W [] = true :: u0 /\
        lstC xs k W (psO r) (psG r) (fN xs k Q W 0) = encC l0 /\
        ownO xs k W (psG r) (fN xs k Q W 0) = encC lo /\
        okCP (binV (ff r)) (dropC (binV (oo r)) l0) lo ((irunW m xs Pg b c).regs r) = true) :
    HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c := by
  apply Found.Pnp1656.honI_of xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c u hu hj hd hpc hle
  · exact Found.Pnp1677.allA_of xs k s W _ (itemP Q W) C0 C1 Ps K0 P1 P2 Hh recs F0 F1 s0 s1 h0v h1v hiv lowv lbv T HR
  · exact hE
  · intro r hr
    obtain ⟨a0, a1, af, ac, _⟩ := HO r hr
    exact Found.Pnp1683.coRd_place xs k s W Q T Q0 Q1 Cl _ r (oo r) (ff r) a0 a1 af ac
  · intro r hr
    obtain ⟨a0, a1, _, _, u0, l0, lo, b0, b1, b2, b3⟩ := HO r hr
    exact Found.Pnp1683.okOC_place xs k Q W T r (psO r) (psG r) _ _ u0 l0 lo (oo r) (ff r) a0 a1 b0 b1 b2 b3

end Found.Pnp1684

#print axioms Found.Pnp1684.honI_item
