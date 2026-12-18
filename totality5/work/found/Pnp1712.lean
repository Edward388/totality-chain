/-
  T330 piece 1712. found/Pnp1712 -- the readout pre-check hypothesis in a satisfiable form (route (a)-2,
  PNP_MAP note 91 progress 361, completeness step H6s-8a): in coRd_place (Pnp1683) and honI_item2
  (Pnp1691) the claim hypothesis was "for every u, the claim cell is false :: u or it is true :: L with
  the skip equation"; with the flag off the cell is one fixed list false :: u0, so the statement fails
  for every other u and no honest string meets it. coRd_place2 and honI_item3 take instead "the cell
  is false :: u for some u, or true :: L with the skip equation"; the proofs only used the case of the
  cell's own tail, so they go through unchanged.

  coRd_place2, honI_item3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1691

namespace Found.Pnp1712

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (okCP)
open Found.Pnp1362 (oC)
open Found.Pnp1437 (itemP)
open Found.Pnp1596 (coRd)
open Found.Pnp1361 (okOC)
open Found.Pnp1359 (lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1237 (irunW)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (okRC lstC)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)

theorem coRd_place2 (xs : List (List Bool)) (k s W Q T : Nat) (Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (r : Nat)
    (o f : List Bool)
    (h0 : rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = o)
    (h1 : rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = f)
    (hf : binV f = binV (rdL xs k (binV (rA (Q0 r) jv)) s []))
    (hc : (Exists fun u => rdL xs k (binV (rA (Cl r) jv)) W [] = false :: u) \/
      Exists fun L => rdL xs k (binV (rA (Cl r) jv)) W [] = true :: L /\
        binV o + pw 2 s * binV (rdL xs k (binV (rA (Q1 r) L)) W []) = pw 2 s * binV (rdL xs k (binV (rA (Q1 r) jv)) W [])) :
    coRd xs k s W W (itemP Q W + 8 * W * T) Q0 Q1 Cl jv r = true := by
  show Found.Pnp1588.coB xs k s W (Q0 r) (Q1 r) (fldA xs k (oC (itemP Q W + 8 * W * T) W r) W 0)
    (fldA xs k (oC (itemP Q W + 8 * W * T) W r) W 1) jv (rdL xs k (binV (rA (Cl r) jv)) W []) = true
  rw [Found.Pnp1683.out_read xs k Q W T r 0 o h0, Found.Pnp1683.out_read xs k Q W T r 1 f h1]
  cases e : rdL xs k (binV (rA (Cl r) jv)) W [] with
  | nil =>
    cases hc with
    | inl h => obtain ⟨_, h⟩ := h; rw [e] at h; exact nomatch h
    | inr h => obtain ⟨L, hL, _⟩ := h; rw [e] at hL; exact nomatch hL
  | cons b u =>
    cases b with
    | false => exact Found.Pnp1662.coB_off xs k s W _ _ o f jv u hf
    | true =>
      cases hc with
      | inl h => obtain ⟨_, h⟩ := h; rw [e] at h; exact Bool.noConfusion (List.cons.inj h).1
      | inr h =>
        obtain ⟨L, hL, ho⟩ := h
        rw [e] at hL
        have eL : u = L := (List.cons.inj hL).2
        rw [eL]
        exact Found.Pnp1662.coB_on xs k s W _ _ o f jv L hf ho

theorem honI_item3 (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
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
      ((Exists fun v => rdL xs k (binV (rA (Cl r) (fN xs k Q W 0))) W [] = false :: v) \/
        Exists fun L => rdL xs k (binV (rA (Cl r) (fN xs k Q W 0))) W [] = true :: L /\
          binV (oo r) + pw 2 s * binV (rdL xs k (binV (rA (Q1 r) L)) W []) =
            pw 2 s * binV (rdL xs k (binV (rA (Q1 r) (fN xs k Q W 0))) W [])) /\
      Exists fun u0 : List Bool => Exists fun l0 : List (Option Bool) => Exists fun lo : List (Option Bool) =>
        fixC (rdL xs k (binV (rA (psO r) (fN xs k Q W 0))) W []) = some u0 /\
        lstC xs k W (psO r) (psG r) (fN xs k Q W 0) = encC l0 /\
        ownO xs k W (psG r) (fN xs k Q W 0) = encC lo /\
        okCP (binV (ff r)) (dropC (binV (oo r)) l0) lo ((irunW m xs Pg b c).regs r) = true) :
    HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c := by
  apply Found.Pnp1656.honI_of xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c u hu hj hd hpc hle
  · exact Found.Pnp1677.allA_of xs k s W _ (itemP Q W) C0 C1 Ps K0 P1 P2 Hh recs F0 F1 s0 s1 h0v h1v hiv lowv lbv T HR
  · exact hE
  · intro r hr
    obtain ⟨a0, a1, af, ac, _⟩ := HO r hr
    exact coRd_place2 xs k s W Q T Q0 Q1 Cl _ r (oo r) (ff r) a0 a1 af ac
  · intro r hr
    obtain ⟨a0, a1, _, _, u0, l0, lo, b0, b1, b2, b3⟩ := HO r hr
    exact Found.Pnp1691.okOC_placeG xs k Q W T r (psO r) (psG r) _ _ u0 l0 lo (oo r) (ff r) a0 a1 b0 b1 b2 b3

end Found.Pnp1712

#print axioms Found.Pnp1712.coRd_place2
#print axioms Found.Pnp1712.honI_item3
