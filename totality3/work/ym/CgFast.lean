/-
  ym/CgFast — T45, G78k: a fast natural-number Clebsch–Gordan sum for kernel checks.
    cg j k n = 1  iff  k ∈ {|j−n|, |j−n|+2, …, |j−n|+2·min(j,n)}        (cg_ind)
  so Σ_k b_k cg(j,k,n) is a stride-2 sum of min(j,n)+1 entries of b starting at |j−n| (sk), with no per-pair
  recursion. cgcF = cgcN, ZNF = ZN, rungsLUF = rungsLU, rungOKF = rungOKG: a rung certificate may be checked
  with the fast functions and read back as the original statement.
  Lean 4 core only, no axioms.
-/
import ym.CgSplit
import ym.RefDataG
import ym.RefData

namespace CgFast

open SU2Haar Fusion CgSplit

/-- ind0 c k = 1 iff k = 2i for some i < c -/
def ind0 : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 1
  | _ + 1, 1 => 0
  | c + 1, k + 2 => ind0 c k

/-- ind c s k = 1 iff k = s + 2i for some i < c -/
def ind : Nat → Nat → Nat → Nat
  | c, 0, k => ind0 c k
  | _, _ + 1, 0 => 0
  | c, s + 1, k + 1 => ind c s k

/-- minimum -/
def mn : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | j + 1, n + 1 => mn j n + 1

/-- sk b c s = Σ_{i < c} b_{s + 2i} -/
def sk : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: _, 0, _ => 0
  | x :: b, c + 1, 0 => x + sk b c 1
  | _ :: b, c + 1, s + 1 => sk b (c + 1) s

theorem ind_c0 : ∀ s k, ind 0 s k = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | s + 1, k + 1 => ind_c0 s k

theorem ind_one : ∀ n k, ind 1 n k = dl n k
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, _ + 2 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => ind_one n k

theorem ind_zero : ∀ c s, ind (c + 1) s 0 = dl s 0
  | _, 0 => rfl
  | _, _ + 1 => rfl

theorem ind_split : ∀ c d m, ind (c + 1) d m = dl d m + ind c (d + 2) m
  | _, 0, 0 => rfl
  | _, 0, 1 => rfl
  | c, 0, k + 2 => by
    show ind0 c k = 0 + ind0 c k
    exact (Nat.zero_add _).symm
  | _, _ + 1, 0 => rfl
  | c, d + 1, m + 1 => ind_split c d m

theorem ind_s1 : ∀ c k, ind (c + 1) 0 (k + 1) = ind c 1 k
  | _, 0 => rfl
  | _, _ + 1 => rfl

theorem dl_dist : ∀ a b, dl (dist a b) 0 = dl a b
  | 0, b => dl_symm b 0
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => dl_dist a b

/-- the step in j of the indicator form -/
theorem q_step : ∀ j n c k, ind (mn j n + c + 1) (dist j n) k + dl (k + j + 2) n
    = ind (mn (j + 1) n + c + 1) (dist (j + 1) n) (k + 1)
  | 0, 0, c, k => by
    show ind (0 + c + 1) 0 k + 0 = ind (0 + c + 1) 0 k
    exact Nat.add_zero _
  | j + 1, 0, c, k => by
    show ind (0 + c + 1) (j + 1) k + 0 = ind (0 + c + 1) (j + 1) k
    exact Nat.add_zero _
  | 0, n + 1, c, k => by
    show ind (0 + c + 1) (n + 1) k + dl (k + 0 + 2) (n + 1) = ind (0 + 1 + c + 1) n (k + 1)
    rw [ind_split (0 + 1 + c) n (k + 1), show 0 + 1 + c = c + 1 by lib_nat, show 0 + c + 1 = c + 1 by lib_nat,
      show k + 0 + 2 = k + 1 + 1 by lib_nat]
    show ind (c + 1) (n + 1) k + dl (k + 1) n = dl n (k + 1) + ind (c + 1) (n + 1) k
    rw [dl_symm (k + 1) n]
    exact Nat.add_comm _ _
  | j + 1, n + 1, c, k => by
    show ind (mn j n + 1 + c + 1) (dist j n) k + dl (k + (j + 1) + 2) (n + 1)
      = ind (mn (j + 1) n + 1 + c + 1) (dist (j + 1) n) (k + 1)
    have e1 : ∀ a, a + 1 + c + 1 = a + (c + 1) + 1 := fun a => by lib_nat
    rw [e1 (mn j n), e1 (mn (j + 1) n), show k + (j + 1) + 2 = k + j + 2 + 1 by lib_nat]
    exact q_step j n (c + 1) k

/-- **cg as a stride-2 indicator** -/
theorem cg_ind : ∀ j k n, cg j k n = ind (mn j n + 1) (dist j n) k
  | 0, k, n => by
    show dl k n = ind (0 + 1) n k
    rw [dl_symm k n]
    exact (ind_one n k).symm
  | j + 1, 0, n => by
    show dl (j + 1) n = ind (mn (j + 1) n + 1) (dist (j + 1) n) 0
    rw [ind_zero, dl_dist]
  | j + 1, k + 1, n => by
    show cg j k n + dl (k + j + 2) n = ind (mn (j + 1) n + 1) (dist (j + 1) n) (k + 1)
    rw [cg_ind j k n]
    exact q_step j n 0 k

theorem dot_ext (g h : Nat → Nat) (e : ∀ k, g k = h k) : ∀ m b, CertSound.dotN m b g = CertSound.dotN m b h
  | _, [] => rfl
  | m, x :: b => by
    show x * g m + CertSound.dotN (m + 1) b g = x * h m + CertSound.dotN (m + 1) b h
    rw [e m, dot_ext g h e (m + 1) b]

theorem dot_shift (g : Nat → Nat) : ∀ b m, CertSound.dotN (m + 1) b g = CertSound.dotN m b (fun k => g (k + 1))
  | [], _ => rfl
  | x :: b, m => by
    show x * g (m + 1) + CertSound.dotN (m + 1 + 1) b g
      = x * g (m + 1) + CertSound.dotN (m + 1) b (fun k => g (k + 1))
    rw [dot_shift g b (m + 1)]

theorem dot_zero (g : Nat → Nat) (hg : ∀ k, g k = 0) : ∀ b m, CertSound.dotN m b g = 0
  | [], _ => rfl
  | x :: b, m => by
    show x * g m + CertSound.dotN (m + 1) b g = 0
    rw [hg m, dot_zero g hg b (m + 1), Nat.mul_zero, Nat.add_zero]

theorem dot_sk : ∀ b c s, CertSound.dotN 0 b (fun k => ind c s k) = sk b c s
  | [], _, _ => rfl
  | x :: b, 0, s => dot_zero (fun k => ind 0 s k) (fun k => ind_c0 s k) (x :: b) 0
  | x :: b, c + 1, 0 => by
    show x * 1 + CertSound.dotN (0 + 1) b (fun k => ind (c + 1) 0 k) = x + sk b c 1
    rw [dot_shift (fun k => ind (c + 1) 0 k) b 0]
    rw [dot_ext (fun k => ind (c + 1) 0 (k + 1)) (fun k => ind c 1 k) (fun k => ind_s1 c k) 0 b, dot_sk b c 1,
      Nat.mul_one]
  | x :: b, c + 1, s + 1 => by
    show x * 0 + CertSound.dotN (0 + 1) b (fun k => ind (c + 1) (s + 1) k) = sk b (c + 1) s
    rw [dot_shift (fun k => ind (c + 1) (s + 1) k) b 0]
    show x * 0 + CertSound.dotN 0 b (fun k => ind (c + 1) s k) = sk b (c + 1) s
    rw [dot_sk b (c + 1) s, Nat.mul_zero, Nat.zero_add]

/-- the inner Clebsch–Gordan sum as a stride-2 sum -/
theorem inner (b : List Nat) (j n : Nat) :
    CertSound.dotN 0 b (fun k => cg j k n) = sk b (mn j n + 1) (dist j n) := by
  rw [dot_ext (fun k => cg j k n) (fun k => ind (mn j n + 1) (dist j n) k) (fun k => cg_ind j k n) 0 b]
  exact dot_sk b _ _

/-- fast Clebsch–Gordan product sum -/
def cgcF (la lb : List Nat) (n : Nat) : Nat := CertSound.dotN 0 la (fun j => sk lb (mn j n + 1) (dist j n))

theorem cgcF_eq (la lb : List Nat) (n : Nat) : cgcF la lb n = CertSound.cgcN la lb n := by
  unfold cgcF CertSound.cgcN
  exact (dot_ext (fun j => CertSound.dotN 0 lb (fun k => cg j k n)) (fun j => sk lb (mn j n + 1) (dist j n))
    (fun j => inner lb j n) 0 la).symm

theorem listN_ext (f g : Nat → Nat) (h : ∀ t, f t = g t) : ∀ m N, HeatLadder.listN f m N = HeatLadder.listN g m N
  | _, 0 => rfl
  | m, N + 1 => by
    show f m :: HeatLadder.listN f (m + 1) N = g m :: HeatLadder.listN g (m + 1) N
    rw [h m, listN_ext f g h (m + 1) N]

/-- fast first product -/
def ZNF (H : List Nat) (M : Nat) : List Nat := HeatLadder.listN (fun t => cgcF H H t) 0 (2 * M + 3)

theorem ZNF_eq (H : List Nat) (M : Nat) : ZNF H M = HeatLadder.ZN H M := by
  unfold ZNF HeatLadder.ZN
  exact listN_ext (fun t => cgcF H H t) (fun t => CertSound.cgcN H H t) (fun t => cgcF_eq H H t) 0 _

/-- fast head cross check -/
def rungsLUF (Hlo Hup K2 : List Nat) (Mlo Mup e : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => rungsLUF Hlo Hup K2 Mlo Mup e N &&
      Nat.ble ((cgcF (ZNF Hup Mup) (ZNF Hup Mup) (N + 1) + e) ^ 4 * (N + 1) ^ 3 * HeatLadder.coN K2 N)
        (cgcF (ZNF Hlo Mlo) (ZNF Hlo Mlo) N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1))

theorem rungsLUF_eq (Hlo Hup K2 : List Nat) (Mlo Mup e : Nat) : ∀ N,
    rungsLUF Hlo Hup K2 Mlo Mup e N = RungCheck.rungsLU Hlo Hup K2 Mlo Mup e N
  | 0 => rfl
  | N + 1 => by
    show (rungsLUF Hlo Hup K2 Mlo Mup e N &&
      Nat.ble ((cgcF (ZNF Hup Mup) (ZNF Hup Mup) (N + 1) + e) ^ 4 * (N + 1) ^ 3 * HeatLadder.coN K2 N)
        (cgcF (ZNF Hlo Mlo) (ZNF Hlo Mlo) N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1)))
      = (RungCheck.rungsLU Hlo Hup K2 Mlo Mup e N &&
      Nat.ble ((CertSound.cgcN (HeatLadder.ZN Hup Mup) (HeatLadder.ZN Hup Mup) (N + 1) + e) ^ 4 * (N + 1) ^ 3 *
          HeatLadder.coN K2 N)
        (CertSound.cgcN (HeatLadder.ZN Hlo Mlo) (HeatLadder.ZN Hlo Mlo) N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1)))
    rw [rungsLUF_eq Hlo Hup K2 Mlo Mup e N, cgcF_eq (ZNF Hup Mup) (ZNF Hup Mup) (N + 1),
      cgcF_eq (ZNF Hlo Mlo) (ZNF Hlo Mlo) N, ZNF_eq Hup Mup, ZNF_eq Hlo Mlo]

/-- fast form of all checks of one rung -/
def rungOKF (M0 : Nat) (K1 : List Nat) (P1 a1 d1 c1 e1 : Nat) (K2 : List Nat) (P2 a2 d2 : Nat) (Hlo Hup PL PH : List Nat)
    (T S J err τ : Nat) : Bool :=
  Nat.beq Hlo.length (M0 + 2) && Nat.beq Hup.length (M0 + 2) && Nat.beq (M0 + 2) (P1 + 2 + 1 + T) &&
  RefBounds.headLE Hlo K1 (P1 + 2 + 1) && RefBounds.tailLo Hlo (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) a1 d1 T &&
  RefBounds.headLE K1 Hup (P1 + 2 + 1) && RefBounds.tailUp Hup (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) c1 e1 T &&
  Nat.ble (c1 * HeatLadder.coN Hup (M0 + 1) * (M0 + 1 + 1 + 1) + 2 * c1 * τ) (e1 * τ) &&
  Nat.ble (τ * (CertSound.dotN 0 Hup (fun k => k + 1) + τ + CertSound.dotN 0 Hup (fun k => k + 1)) *
      ((CertSound.dotN 0 Hup (fun k => k + 1) + τ) * (CertSound.dotN 0 Hup (fun k => k + 1) + τ) +
        CertSound.dotN 0 Hup (fun k => k + 1) * CertSound.dotN 0 Hup (fun k => k + 1))) err &&
  rungsLUF Hlo Hup K2 M0 M0 err (P2 + 2) &&
  Nat.ble ((cgcF (ZNF Hup M0) (ZNF Hup M0) (P2 + 2 + 1) + err) ^ 4 * (P2 + 2 + 1) ^ 3 * S)
    (cgcF (ZNF Hlo M0) (ZNF Hlo M0) (P2 + 2) ^ 4 * (P2 + 2 + 2) ^ 3 * HeatLadder.coN PL J) &&
  Nat.ble (HeatLadder.coN PL 0 * d2) (a2 * S) && Nat.ble (a2 * S) (HeatLadder.coN PH 0 * d2) &&
  PairLo.stepsOK (0 :: PL) (0 :: PH) S J && Nat.ble 1 S && Nat.ble 1 J && Nat.ble (P2 + 2 + J + 1) (4 * (M0 + 2))

/-- **the fast rung check equals the original one** -/
theorem rungOKG_eq (M0 : Nat) (K1 : List Nat) (P1 a1 d1 c1 e1 : Nat) (K2 : List Nat) (P2 a2 d2 : Nat)
    (Hlo Hup PL PH : List Nat) (T S J err τ : Nat) :
    RefDataG.rungOKG M0 K1 P1 a1 d1 c1 e1 K2 P2 a2 d2 Hlo Hup PL PH T S J err τ
      = rungOKF M0 K1 P1 a1 d1 c1 e1 K2 P2 a2 d2 Hlo Hup PL PH T S J err τ := by
  unfold RefDataG.rungOKG rungOKF
  rw [rungsLUF_eq Hlo Hup K2 M0 M0 err (P2 + 2), cgcF_eq (ZNF Hup M0) (ZNF Hup M0) (P2 + 2 + 1),
    cgcF_eq (ZNF Hlo M0) (ZNF Hlo M0) (P2 + 2), ZNF_eq Hup M0, ZNF_eq Hlo M0]

/-- fast form of RefData.rungOK (exact part 70) -/
def rungOKF70 (K1 : List Nat) (P1 a1 d1 c1 e1 : Nat) (K2 : List Nat) (P2 a2 d2 : Nat) (Hlo Hup PL PH : List Nat)
    (T S J err τ : Nat) : Bool :=
  Nat.beq Hlo.length (68 + 2) && Nat.beq Hup.length (68 + 2) && Nat.beq (68 + 2) (P1 + 2 + 1 + T) &&
  RefBounds.headLE Hlo K1 (P1 + 2 + 1) && RefBounds.tailLo Hlo (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) a1 d1 T &&
  RefBounds.headLE K1 Hup (P1 + 2 + 1) && RefBounds.tailUp Hup (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) c1 e1 T &&
  Nat.ble (c1 * HeatLadder.coN Hup (68 + 1) * (68 + 1 + 1 + 1) + 2 * c1 * τ) (e1 * τ) &&
  Nat.ble (τ * (CertSound.dotN 0 Hup (fun k => k + 1) + τ + CertSound.dotN 0 Hup (fun k => k + 1)) *
      ((CertSound.dotN 0 Hup (fun k => k + 1) + τ) * (CertSound.dotN 0 Hup (fun k => k + 1) + τ) +
        CertSound.dotN 0 Hup (fun k => k + 1) * CertSound.dotN 0 Hup (fun k => k + 1))) err &&
  rungsLUF Hlo Hup K2 68 68 err (P2 + 2) &&
  Nat.ble ((cgcF (ZNF Hup 68) (ZNF Hup 68) (P2 + 2 + 1) + err) ^ 4 * (P2 + 2 + 1) ^ 3 * S)
    (cgcF (ZNF Hlo 68) (ZNF Hlo 68) (P2 + 2) ^ 4 * (P2 + 2 + 2) ^ 3 * HeatLadder.coN PL J) &&
  Nat.ble (HeatLadder.coN PL 0 * d2) (a2 * S) && Nat.ble (a2 * S) (HeatLadder.coN PH 0 * d2) &&
  PairLo.stepsOK (0 :: PL) (0 :: PH) S J && Nat.ble 1 S && Nat.ble J 6

/-- **the fast rung check equals RefData.rungOK** -/
theorem rungOK_eq (K1 : List Nat) (P1 a1 d1 c1 e1 : Nat) (K2 : List Nat) (P2 a2 d2 : Nat)
    (Hlo Hup PL PH : List Nat) (T S J err τ : Nat) :
    RefData.rungOK K1 P1 a1 d1 c1 e1 K2 P2 a2 d2 Hlo Hup PL PH T S J err τ
      = rungOKF70 K1 P1 a1 d1 c1 e1 K2 P2 a2 d2 Hlo Hup PL PH T S J err τ := by
  unfold RefData.rungOK rungOKF70
  rw [rungsLUF_eq Hlo Hup K2 68 68 err (P2 + 2), cgcF_eq (ZNF Hup 68) (ZNF Hup 68) (P2 + 2 + 1),
    cgcF_eq (ZNF Hlo 68) (ZNF Hlo 68) (P2 + 2), ZNF_eq Hup 68, ZNF_eq Hlo 68]

/-- a small sanity check -/
theorem cgcF_small : cgcF [1, 2, 3] [4, 5] 1 = CertSound.cgcN [1, 2, 3] [4, 5] 1 := by decide

end CgFast

#print axioms CgFast.ind_c0
#print axioms CgFast.ind_one
#print axioms CgFast.ind_zero
#print axioms CgFast.ind_split
#print axioms CgFast.ind_s1
#print axioms CgFast.dl_dist
#print axioms CgFast.q_step
#print axioms CgFast.cg_ind
#print axioms CgFast.dot_ext
#print axioms CgFast.dot_shift
#print axioms CgFast.dot_zero
#print axioms CgFast.dot_sk
#print axioms CgFast.inner
#print axioms CgFast.cgcF_eq
#print axioms CgFast.listN_ext
#print axioms CgFast.ZNF_eq
#print axioms CgFast.rungsLUF_eq
#print axioms CgFast.rungOKG_eq
#print axioms CgFast.rungOK_eq
#print axioms CgFast.cgcF_small
