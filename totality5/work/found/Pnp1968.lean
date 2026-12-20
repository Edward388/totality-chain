/-
  T330 piece 1968. found/Pnp1968 -- the first part of the checker head (route (a)-2, concrete checker H10-m):
  HeadAL puts the width supply onesL W into WS and into the field group G (HL, Pnp1961), reads the J count of
  the witness into nJs in unary (CntRdL, Pnp1966) and runs the J prelude (JPreAtL, Pnp1963). headA_run: from
  the empty register state the run either rejects at Nn or reaches the end with the J list sorted, the J scan
  state JI at position W, the item list start W + nJ W in R3 + 16, nJs = onesL nJ, WS = onesL W, and every
  register outside the areas R3 .. R3 + 91 and R2 .. R2 + 91, the J registers, WS and the count group empty.
  The count group (G .. G + 4, D, t, v, nJs) lies above R2 + 92.

  ne_lt, lt_big, csA, HeadAL, headA_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1967
import found.Pnp1966
import found.Pnp1963
import found.Pnp1958

namespace Found.Pnp1968

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1449 (JI)
open Found.Pnp1446 (jE)
open Found.Pnp1430 (fN)
open Found.Pnp1961 (HL hlen applyR)

theorem ne_lt (a b : Nat) (h : a < b) : Nat.beq b a = false :=
  Found.Pnp1289.hcd' b a (Found.Pnp1958.beq_of_lt a b h)

theorem lt_big (a b R3 R2 : Nat) (ha : a < R3) (h32 : R3 + 92 <= R2) (hb : R2 + 92 <= b) : a < b :=
  Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_add_right R3 92) (Nat.le_trans h32 (Nat.le_trans (Nat.le_add_right R2 92) hb)))

def csA (WS G W : Nat) : List (Nat × List Bool) := (WS, onesL W) :: (G, onesL W) :: []

def HeadAL (o k R2 R3 WS Jn Jt Jv Fs Ps G D t v nJs Nn W : Nat) : List IIns :=
  HL (csA WS G W) ++ (Found.Pnp1966.CntRdL (o + hlen (csA WS G W)) k G D t nJs v ++
    Found.Pnp1963.JPreAtL (o + hlen (csA WS G W) + 44) k R2 R3 WS Jn Jt Jv Fs Ps Nn (o + hlen (csA WS G W) + 44 + 199))

theorem headA_run (xs : List (List Bool)) (q : List IIns) (o k R2 R3 WS Jn Jt Jv Fs Ps G D t v nJs Nn W : Nat)
    (h : CodeAt q o (HeadAL o k R2 R3 WS Jn Jt Jv Fs Ps G D t v nJs Nn W))
    (h32 : R3 + 92 <= R2) (hW : WS < R3) (hn : Jn < R3) (ht : Jt < R3) (hv : Jv < R3) (hf : Fs < R3) (hp : Ps < R3)
    (hnt : Nat.beq Jn Jt = false) (hnv : Nat.beq Jn Jv = false) (hnf : Nat.beq Jn Fs = false) (hnp : Nat.beq Jn Ps = false)
    (htv : Nat.beq Jt Jv = false) (htf : Nat.beq Jt Fs = false) (htp : Nat.beq Jt Ps = false)
    (hvf : Nat.beq Jv Fs = false) (hvp : Nat.beq Jv Ps = false) (hpf : Nat.beq Ps Fs = false)
    (hWn : Nat.beq WS Jn = false) (hWt : Nat.beq WS Jt = false) (hWv : Nat.beq WS Jv = false)
    (hWf : Nat.beq WS Fs = false) (hWp : Nat.beq WS Ps = false)
    (hG : forall j, j <= 4 -> R2 + 92 <= G + j) (hDb : R2 + 92 <= D) (htb : R2 + 92 <= t) (hvb : R2 + 92 <= v)
    (hnb : R2 + 92 <= nJs)
    (hDG : forall j, j <= 4 -> Nat.beq D (G + j) = false) (hd : Found.Pnp1323.Dist4 D t nJs v)
    (htG : forall j, j <= 4 -> Nat.beq t (G + j) = false) (huG : forall j, j <= 4 -> Nat.beq nJs (G + j) = false)
    (hvG : forall j, j <= 4 -> Nat.beq v (G + j) = false)
    (x : Nat -> List Bool) (hx : forall i, x i = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (o + hlen (csA WS G W) + 44 + 199) y /\
        (forall i, i + 1 < binV (fN xs k 0 W 0) ->
          binV (jE xs k (0 + 1 * W) W i) < binV (jE xs k (0 + 1 * W) W (i + 1))) /\
        JI xs k R2 W Jv Jn y (0 + 1 * W) (binV (fN xs k 0 W 0)) 0 /\
        binV (y (R3 + 16)) = 0 + 1 * W + binV (fN xs k 0 W 0) * W /\
        y nJs = onesL (binV (fN xs k 0 W 0)) /\ y WS = onesL W /\
        forall i, ((i < R3 \/ R3 + 92 <= i) /\ (i < R2 \/ R2 + 92 <= i)) -> Nat.beq i Jn = false ->
          Nat.beq i Jt = false -> Nat.beq i Jv = false -> Nat.beq i Fs = false -> Nat.beq i Ps = false ->
          Nat.beq i WS = false -> (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
          Nat.beq i t = false -> Nat.beq i nJs = false -> Nat.beq i v = false -> y i = []) \/
      IRuns xs q N o x Nn y := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + hlen (csA WS G W)) _ (by rw [Found.Pnp1961.hl_len]) s0.2
  have s1 := Found.Pnp1929.code_app q (o + hlen (csA WS G W)) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o + hlen (csA WS G W) + 44) _ (by rw [Found.Pnp1966.CntRdL_len]) s1.2
  -- 1: the constants
  have R0 := Found.Pnp1961.hl_run xs q (csA WS G W) o x s0.1
  have hGW : Nat.beq G WS = false := ne_lt WS G (lt_big WS G R3 R2 hW h32 (hG 0 (Nat.zero_le 4)))
  have x1e : forall i, Nat.beq i WS = false -> Nat.beq i G = false -> applyR (csA WS G W) x i = [] := fun i a b => by
    show upd (upd x WS (onesL W ++ x WS)) G (onesL W ++ upd x WS (onesL W ++ x WS) G) i = []
    rw [upd_other _ G i _ b, upd_other _ WS i _ a]
    exact hx i
  have x1W : applyR (csA WS G W) x WS = onesL W := by
    show upd (upd x WS (onesL W ++ x WS)) G (onesL W ++ upd x WS (onesL W ++ x WS) G) WS = onesL W
    rw [upd_other _ G WS _ (Found.Pnp1289.hcd' WS G hGW), upd_same, hx WS]
    exact Found.Pnp1294.app_nil2 (onesL W)
  have x1G : applyR (csA WS G W) x (G + 0) = onesL W := by
    show upd (upd x WS (onesL W ++ x WS)) G (onesL W ++ upd x WS (onesL W ++ x WS) G) G = onesL W
    rw [upd_same, upd_other _ WS G _ hGW, hx G]
    exact Found.Pnp1294.app_nil2 (onesL W)
  have bigE : forall b, R2 + 92 <= b -> Nat.beq b WS = false := fun b hb => ne_lt WS b (lt_big WS b R3 R2 hW h32 hb)
  have gj : forall j, 1 <= j -> j <= 4 -> Nat.beq (G + j) G = false := fun j a _ =>
    ne_lt G (G + j) (Nat.add_lt_add_left a G)
  have dG : forall b, R2 + 92 <= b -> (forall j, j <= 4 -> Nat.beq b (G + j) = false) -> Nat.beq b G = false :=
    fun b _ hbG => hbG 0 (Nat.zero_le 4)
  -- 2: the count
  obtain ⟨N1, y1, R1, yu, k1⟩ := Found.Pnp1966.cntrd_run xs q (o + hlen (csA WS G W)) k G D t nJs v W s1.1 hDG hd htG huG hvG
    (applyR (csA WS G W) x) x1G
    (x1e _ (bigE _ (hG 1 (Nat.le_of_ble_eq_true rfl))) (gj 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
    (x1e _ (bigE _ (hG 2 (Nat.le_of_ble_eq_true rfl))) (gj 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
    (x1e _ (bigE _ (hG 3 (Nat.le_of_ble_eq_true rfl))) (gj 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
    (x1e _ (bigE _ (hG 4 (Nat.le_of_ble_eq_true rfl))) (gj 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
    (x1e _ (bigE _ hDb) (dG _ hDb hDG)) (x1e _ (bigE _ htb) (dG _ htb htG)) (x1e _ (bigE _ hnb) (dG _ hnb huG))
    (x1e _ (bigE _ hvb) (dG _ hvb hvG))
  -- a register below R2 + 92 is outside the count group
  have low : forall i, i < R2 + 92 -> y1 i = applyR (csA WS G W) x i := fun i hi =>
    k1 i (fun j hj => Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hi (hG j hj)))
      (Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hi hDb)) (Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hi htb))
      (Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hi hnb)) (Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hi hvb))
  have r3b : R3 <= R2 + 92 := Nat.le_trans (Nat.le_add_right R3 92) (Nat.le_trans h32 (Nat.le_add_right R2 92))
  have lowE : forall i, i < R2 + 92 -> Nat.beq i WS = false -> y1 i = [] := fun i hi a =>
    (low i hi).trans (x1e i a (Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hi (hG 0 (Nat.zero_le 4)))))
  have lo3 : forall a, a < R3 -> a < R2 + 92 := fun a ha => Nat.lt_of_lt_of_le ha r3b
  have WR2 : WS < R2 := Nat.lt_of_lt_of_le hW (Nat.le_trans (Nat.le_add_right R3 92) h32)
  have z2 : forall c, c < 92 -> y1 (R2 + c) = [] := fun c hc =>
    lowE _ (Nat.add_lt_add_left hc R2) (ne_lt WS (R2 + c) (Nat.lt_of_lt_of_le WR2 (Nat.le_add_right R2 c)))
  have z3 : forall c, c < 92 -> y1 (R3 + c) = [] := fun c hc =>
    lowE _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R3) h32) (Nat.le_add_right R2 92))
      (ne_lt WS (R3 + c) (Nat.lt_of_lt_of_le hW (Nat.le_add_right R3 c)))
  have xW1 : y1 WS = onesL W := (low WS (lo3 WS hW)).trans x1W
  have he := Found.Pnp1963.JPreAt_of_code q (o + hlen (csA WS G W) + 44) k R2 R3 WS Jn Jt Jv Fs Ps Nn
    (o + hlen (csA WS G W) + 44 + 199) r2
  obtain ⟨N2, y2, hor⟩ := Found.Pnp1967.jpre_runF xs q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he
    h32 hW hn ht hv hf hp hnt hnv hnf hnp htv htf htp hvf hvp hpf W y1 z2 z3 xW1
    (lowE Jn (lo3 Jn hn) (Found.Pnp1289.hcd' Jn WS hWn)) (lowE Jt (lo3 Jt ht) (Found.Pnp1289.hcd' Jt WS hWt))
    (lowE Jv (lo3 Jv hv) (Found.Pnp1289.hcd' Jv WS hWv)) (lowE Fs (lo3 Fs hf) (Found.Pnp1289.hcd' Fs WS hWf))
  have R01 := iruns_seq xs q _ N1 _ _ _ _ _ _ R0 R1
  cases hor with
  | inr F => exact ⟨_, y2, Or.inr (iruns_seq xs q _ N2 _ _ _ _ _ _ R01 F)⟩
  | inl OK =>
    obtain ⟨Rj, srt, ji, pos, k2⟩ := OK
    have bigJ : forall a, a < R3 -> Nat.beq nJs a = false := fun a ha => ne_lt a nJs (lt_big a nJs R3 R2 ha h32 hnb)
    have nA : (nJs < R3 \/ R3 + 92 <= nJs) /\ (nJs < R2 \/ R2 + 92 <= nJs) :=
      ⟨Or.inr (Nat.le_trans h32 (Nat.le_trans (Nat.le_add_right R2 92) hnb)), Or.inr hnb⟩
    refine ⟨_, y2, Or.inl ⟨iruns_seq xs q _ N2 _ _ _ _ _ _ R01 Rj, srt, ji, pos, ?_, ?_, ?_⟩⟩
    · rw [k2 nJs nA (bigJ Jn hn) (bigJ Jt ht) (bigJ Jv hv) (bigJ Fs hf) (bigJ Ps hp)]
      exact yu
    · rw [k2 WS ⟨Or.inl hW, Or.inl WR2⟩ hWn hWt hWv hWf hWp]
      exact xW1
    · intro i hA a b c d e f hg hD ht' hu hv'
      rw [k2 i hA a b c d e, k1 i hg hD ht' hu hv']
      exact x1e i f (hg 0 (Nat.zero_le 4))

end Found.Pnp1968

#print axioms Found.Pnp1968.ne_lt
#print axioms Found.Pnp1968.lt_big
#print axioms Found.Pnp1968.csA
#print axioms Found.Pnp1968.HeadAL
#print axioms Found.Pnp1968.headA_run
