/-
  T330 piece 2127. found/Pnp2127 -- loading the registers of a last-toucher branch (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): for a fixed register r and slot bit e the branch reads the claim
  cell of j + 1 into U (CofAt, Pnp2121, pointer bits ps1), copies j onto Nr and adds one, reads the high
  chunk of j + 1 into H (HiRAt, Pnp2122, register bits ps2) and adds e to it (IncsAt: e copies of IIncAt,
  incs_run). load_run: from j in J, the supplies and empty work registers, the run ends with U holding the
  cell, Nr holding incL j and H holding a number of value hiR (j + 1) + e, the supplies and J kept, the
  work registers empty and every other register kept.

  IncsAt, incs_b, incs_run, LoadAt, load_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2126

namespace Found.Pnp2127

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL incL lead Keep binV_inc)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA CopyAt copy_run)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp2121 (gg CofAt cof_run)
open Found.Pnp2122 (HiRAt hir_run)

/-- c increments of register H in a row, ending at e. -/
def IncsAt (q : List IIns) (o H t : Nat) : Nat -> Nat -> Prop
  | 0, e => e = o
  | c + 1, e => IIncAt q o H t /\ IncsAt q (o + 7) H t c e

theorem incs_b (L c ld N2 : Nat) (hl : ld <= L) (h2 : N2 <= c * (6 * (L + 1 + c) + 3)) :
    6 * ld + 3 + N2 <= (c + 1) * (6 * (L + (c + 1)) + 3) := by
  have e : (c + 1) * (6 * (L + (c + 1)) + 3) = (6 * (L + (c + 1)) + 3) + c * (6 * (L + 1 + c) + 3) := by lib_nat
  rw [e]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans hl (Nat.le_add_right L _))) 3) h2

theorem incs_v (v c : Nat) : v + 1 + c = v + (c + 1) := by lib_nat

theorem incs_run (xs : List (List Bool)) (q : List IIns) (H t : Nat) (hHt : Nat.beq H t = false) :
    forall (c o e : Nat) (l : List Bool) (x : Nat -> List Bool), IncsAt q o H t c e -> x H = l -> x t = [] ->
      Exists fun N => Exists fun y => N <= c * (6 * (l.length + c) + 3) /\ IRuns xs q N o x e y /\
        binV (y H) = binV l + c /\ (y H).length <= l.length + c /\ y t = [] /\ Keep H t x y
  | 0, o, e, l, x, he, hl, ht => by
    have ee : e = o := he
    rw [ee]
    exact ⟨0, x, Nat.zero_le _, ⟨rfl, fun _ => rfl⟩, by rw [hl]; rfl, by rw [hl]; exact Nat.le_refl _, ht, fun _ _ _ => rfl⟩
  | c + 1, o, e, l, x, he, hl, ht => by
    obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q o H t he.1 hHt l x hl ht
    obtain ⟨N2, y2, b2, R2, a2, l2, t2, k2⟩ := incs_run xs q H t hHt c (o + 7) e (incL l) y1 he.2 a1 t1
    refine ⟨N1 + N2, y2, ?_, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, ?_, t2, Found.Pnp779.keep_trans H t _ _ _ k1 k2⟩
    · have b2' : N2 <= c * (6 * (l.length + 1 + c) + 3) :=
        Nat.le_trans b2 (Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.mul_le_mul_left 6
          (Nat.add_le_add_right (Found.Pnp804.len_incL l) c)) 3))
      exact Nat.le_trans (Nat.add_le_add_right b1 N2) (incs_b l.length c (lead l) N2 (Found.Pnp804.lead_le l) b2')
    · rw [a2, binV_inc]; exact incs_v (binV l) c
    · exact Nat.le_trans l2 (Nat.le_trans (Nat.add_le_add_right (Found.Pnp804.len_incL l) c) (Nat.le_of_eq (incs_v l.length c)))

structure LDis (G J P U Nr Jk H Sw Ss : Nat) : Prop where
  gJ : forall j, 1 <= j -> j <= 4 -> Nat.beq J (G + j) = false
  gP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false
  gU : forall j, 1 <= j -> j <= 4 -> Nat.beq U (G + j) = false
  gN : forall j, 1 <= j -> j <= 4 -> Nat.beq Nr (G + j) = false
  gK : forall j, 1 <= j -> j <= 4 -> Nat.beq Jk (G + j) = false
  gH : forall j, 1 <= j -> j <= 4 -> Nat.beq H (G + j) = false
  gW : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false
  gS : forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false
  jP : Nat.beq J P = false
  jU : Nat.beq J U = false
  jN : Nat.beq J Nr = false
  jK : Nat.beq J Jk = false
  jH : Nat.beq J H = false
  jW : Nat.beq J Sw = false
  jS : Nat.beq J Ss = false
  pU : Nat.beq P U = false
  pN : Nat.beq P Nr = false
  pK : Nat.beq P Jk = false
  pH : Nat.beq P H = false
  pW : Nat.beq P Sw = false
  pS : Nat.beq P Ss = false
  uN : Nat.beq U Nr = false
  uK : Nat.beq U Jk = false
  uH : Nat.beq U H = false
  uW : Nat.beq U Sw = false
  uS : Nat.beq U Ss = false
  nK : Nat.beq Nr Jk = false
  nH : Nat.beq Nr H = false
  nW : Nat.beq Nr Sw = false
  nS : Nat.beq Nr Ss = false
  kH : Nat.beq Jk H = false
  kW : Nat.beq Jk Sw = false
  kS : Nat.beq Jk Ss = false
  hW : Nat.beq H Sw = false
  hS : Nat.beq H Ss = false
  wS : Nat.beq Sw Ss = false

structure LoadAt (q : List IIns) (o k Sw Ss G J P U Nr Jk H e o1 o2 o3 : Nat) (ps1 ps2 : List Bool) : Prop where
  c : CofAt q o k Sw G J P U o1 ps1
  cp : CopyAt q o1 J Nr (G + 2) (o1 + 12)
  inc : IIncAt q (o1 + 12) Nr (G + 2)
  hr : HiRAt q (o1 + 19) k Ss Sw G Nr Jk H o2 ps2
  ie : IncsAt q o2 H (G + 2) e o3

theorem load_run (xs : List (List Bool)) (q : List IIns) (o k Sw Ss G J P U Nr Jk H e o1 o2 o3 : Nat) (ps1 ps2 : List Bool)
    (he : LoadAt q o k Sw Ss G J P U Nr Jk H e o1 o2 o3 ps1 ps2) (d : LDis G J P U Nr Jk H Sw Ss)
    (W s : Nat) (jl : List Bool) (x : Nat -> List Bool)
    (hJ : x J = jl) (hW : x Sw = onesL W) (hS : x Ss = onesL s) (hP : x P = []) (hU : x U = []) (hN : x Nr = [])
    (hK : x Jk = []) (hH : x H = []) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => N <= 64 * (jl.length + W + ps1.length + 1) + ((7 * jl.length + 2) + ((6 * jl.length + 3) +
        (64 * (jl.length + 1 + ps2.length + s + W + 1) + e * (6 * (W + e) + 3)))) /\ IRuns xs q N o x o3 y /\
      y U = rdL xs k (binV (rA ps1 (Found.Pnp1385.bitsW W (binV jl + 1)))) W [] /\ y Nr = incL jl /\
      binV (y H) = binV (rdL xs k (binV (rA ps2 (incL jl)) + s) W []) + e /\ (y H).length <= W + e /\
      y J = jl /\ y Sw = onesL W /\ y Ss = onesL s /\ y P = [] /\ y Jk = [] /\
      y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false -> Nat.beq i P = false ->
        Nat.beq i U = false -> Nat.beq i Nr = false -> Nat.beq i Jk = false -> Nat.beq i H = false -> Nat.beq i Sw = false ->
        Nat.beq i Ss = false -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g21 : Nat.beq (G + 2) (G + 1) = false := gg G 2 1 (Nat.le_of_ble_eq_true rfl)
  have g32 : Nat.beq (G + 3) (G + 2) = false := gg G 3 2 (Nat.le_of_ble_eq_true rfl)
  have g42 : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  -- 1: the claim cell
  obtain ⟨N1, y1, b1, R1, c1U, c1J, c1W, c1P, c1G1, c1G2, c1G3, c1G4, k1⟩ := cof_run xs q o k Sw G J P U o1 ps1 he.c
    d.gJ d.gU d.gW d.gP d.jP d.jW d.jU (hcd' _ _ d.uW) d.pU d.pW
    W jl [] x hJ hW h1 h2 h3 h4 hP hU
  have f1 : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false ->
      Nat.beq i P = false -> Nat.beq i U = false -> Nat.beq i Sw = false -> y1 i = x i :=
    fun i hG a b c f => k1 i hG c f b a
  -- 2, 3: j + 1 onto Nr
  obtain ⟨N2, y2, b2, R2, c2J, c2N, c2t, k2⟩ := copy_run xs q o1 J Nr (G + 2) (o1 + 12) he.cp (d.gJ 2 l2 u2) (d.gN 2 l2 u2)
    d.jN (hcd' _ _ d.jN) (hcd' _ _ (d.gJ 2 l2 u2)) jl [] y1 c1J
    (by rw [f1 Nr d.gN (hcd' _ _ d.jN) (hcd' _ _ d.pN) (hcd' _ _ d.uN) d.nW]; exact hN) c1G2
  rw [Found.Pnp1294.app_nil2] at c2N
  obtain ⟨N3, y3, b3, R3, c3N, c3t, k3⟩ := iinc_run xs q (o1 + 12) Nr (G + 2) he.inc (d.gN 2 l2 u2) jl y2 c2N c2t
  have f3 : forall i, Nat.beq i J = false -> Nat.beq i Nr = false -> Nat.beq i (G + 2) = false -> y3 i = y1 i :=
    fun i a b c => by rw [k3 i b c, k2 i a b c]
  -- 4: the high chunk of j + 1 onto H
  have fx : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false -> Nat.beq i P = false ->
      Nat.beq i U = false -> Nat.beq i Sw = false -> Nat.beq i Nr = false -> y3 i = x i :=
    fun i hG a b c f g => by rw [f3 i a g (hG 2 l2 u2), f1 i hG a b c f]
  obtain ⟨N4, y4, b4, R4, c4H, c4N, c4S, c4W, c4K, c4G1, c4G2, c4G3, c4G4, k4⟩ := hir_run xs q (o1 + 19) k Ss Sw G Nr Jk H o2 ps2 he.hr
    d.gN d.gS d.gW d.gK d.gH d.nS d.nW d.nK d.nH (hcd' _ _ d.wS) (hcd' _ _ d.kS) (hcd' _ _ d.hS)
    (hcd' _ _ d.kW) (hcd' _ _ d.hW) d.kH s W (incL jl) [] y3 c3N
    (by rw [fx Ss d.gS (hcd' _ _ d.jS) (hcd' _ _ d.pS) (hcd' _ _ d.uS) (hcd' _ _ d.wS) (hcd' _ _ d.nS)]; exact hS)
    (by rw [f3 Sw (hcd' _ _ d.jW) (hcd' _ _ d.nW) (d.gW 2 l2 u2)]; exact c1W)
    (by rw [fx Jk d.gK (hcd' _ _ d.jK) (hcd' _ _ d.pK) (hcd' _ _ d.uK) d.kW (hcd' _ _ d.nK)]; exact hK)
    (by rw [f3 (G + 1) (hcd' _ _ (d.gJ 1 l1 u1)) (hcd' _ _ (d.gN 1 l1 u1)) (hcd' _ _ g21)]; exact c1G1) c3t
    (by rw [f3 (G + 3) (hcd' _ _ (d.gJ 3 l3 u3)) (hcd' _ _ (d.gN 3 l3 u3)) g32]; exact c1G3)
    (by rw [f3 (G + 4) (hcd' _ _ (d.gJ 4 l4 u4)) (hcd' _ _ (d.gN 4 l4 u4)) g42]; exact c1G4)
    (by rw [fx H d.gH (hcd' _ _ d.jH) (hcd' _ _ d.pH) (hcd' _ _ d.uH) d.hW (hcd' _ _ d.nH)]; exact hH)
  -- 5: add e
  obtain ⟨N5, y5, b5, R5, v5, n5, t5, k5⟩ := Found.Pnp2127.incs_run xs q H (G + 2) (d.gH 2 l2 u2) e o2 o3 _ y4 he.ie c4H c4G2
  have lenH : (rdL xs k (binV (rA ps2 (incL jl)) + s) W []).length = W := Found.Pnp1339.len_rdL _ _ _ _
  rw [lenH] at b5 n5
  have f4 : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i H = false -> Nat.beq i Ss = false ->
      Nat.beq i Sw = false -> Nat.beq i Jk = false -> Nat.beq i Nr = false -> y5 i = y4 i :=
    fun i hG a _ _ _ _ => k5 i a (hG 2 l2 u2)
  have f5 : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i H = false -> Nat.beq i Ss = false ->
      Nat.beq i Sw = false -> Nat.beq i Jk = false -> Nat.beq i Nr = false -> y5 i = y3 i :=
    fun i hG a b c f g => by rw [f4 i hG a b c f g, k4 i hG a b c f g]
  refine ⟨N1 + (N2 + (N3 + (N4 + N5))), y5, ?_, ?_, ?_, ?_, v5, n5, ?_, ?_, ?_, ?_, ?_, ?_, t5, ?_, ?_, ?_⟩
  · have h3' : N3 <= 6 * jl.length + 3 := Nat.le_trans b3 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Found.Pnp804.lead_le jl)) 3)
    have h4' : N4 <= 64 * (jl.length + 1 + ps2.length + s + W + 1) :=
      Nat.le_trans b4 (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Found.Pnp804.len_incL jl) _) _) _) _))
    exact Nat.add_le_add b1 (Nat.add_le_add b2 (Nat.add_le_add h3' (Nat.add_le_add h4' b5)))
  · exact iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 (iruns_seq xs q N3 _ _ _ _ _ _ _ R3
      (iruns_seq xs q N4 N5 _ _ _ _ _ _ R4 R5)))
  · rw [f5 U d.gU d.uH d.uS d.uW d.uK d.uN,
      f3 U (hcd' _ _ d.jU) d.uN (d.gU 2 l2 u2)]; exact c1U
  · rw [k5 Nr d.nH (d.gN 2 l2 u2)]; exact c4N
  · rw [f4 J d.gJ d.jH d.jS d.jW d.jK d.jN, k4 J d.gJ d.jH d.jS d.jW d.jK d.jN, k3 J d.jN (d.gJ 2 l2 u2)]
    exact c2J
  · rw [k5 Sw (hcd' _ _ d.hW) (d.gW 2 l2 u2)]; exact c4W
  · rw [k5 Ss (hcd' _ _ d.hS) (d.gS 2 l2 u2)]; exact c4S
  · rw [f5 P d.gP d.pH d.pS d.pW d.pK d.pN,
      f3 P (hcd' _ _ d.jP) d.pN (d.gP 2 l2 u2)]; exact c1P
  · rw [k5 Jk d.kH (d.gK 2 l2 u2)]; exact c4K
  · rw [k5 (G + 1) (hcd' _ _ (d.gH 1 l1 u1)) (hcd' _ _ g21)]; exact c4G1
  · rw [k5 (G + 3) (hcd' _ _ (d.gH 3 l3 u3)) g32]; exact c4G3
  · rw [k5 (G + 4) (hcd' _ _ (d.gH 4 l4 u4)) g42]; exact c4G4
  · intro i hG a b c f g hh w s'
    rw [f5 i hG hh s' w g f, fx i hG a b c w f]

end Found.Pnp2127

#print axioms Found.Pnp2127.incs_b
#print axioms Found.Pnp2127.incs_v
#print axioms Found.Pnp2127.incs_run
#print axioms Found.Pnp2127.load_run
