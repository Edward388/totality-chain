/-
  ym/HeatLadder — T45, G78b (core): one rung of the heat ladder is a natural-number check.
  For a natural-number list H (the heat list at a rational q, common denominator dropped — LR order ignores a
  global factor) of length M + 2, let Z = (H·H) and Q_n = (Z·Z)_n computed in ℕ (CertSound.cgcN). Then the
  full-length MK step X ↦ FlowStep.mk X M applied to the cast list H has coefficients
      co (mk H) n = cN(Q_n)⁴ / (n+1)³,
  and the LR cross inequality against a natural-number reference list K2 at level n follows from
      Q_{n+1}⁴ (n+1)³ K2_n ≤ Q_n⁴ (n+2)³ K2_{n+1}   (in ℕ, checked by the kernel).
  Lean 4 core only, no axioms.
-/
import ym.FlowStep
import ym.HoggarFalse
import ym.RatioStep
import ym.GridQ
import ym.SecondRing
import lib.NatSub
import ym.HeatStepMK

namespace HeatLadder

open YMChain LinkIntegral SU2Char MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- natural-number listF -/
def listN (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, N + 1 => f m :: listN f (m + 1) N

theorem len_listN (f : Nat → Nat) : ∀ m N, (listN f m N).length = N
  | _, 0 => rfl
  | m, N + 1 => by show (listN f (m + 1) N).length + 1 = N + 1; rw [len_listN f (m + 1) N]

theorem listF_cast (f : Nat → Nat) : ∀ m N, ListRow.listF (fun t => cN K (f t)) m N = (listN f m N).map (cN K)
  | _, 0 => rfl
  | m, N + 1 => by
    show cN K (f m) :: ListRow.listF (fun t => cN K (f t)) (m + 1) N = cN K (f m) :: (listN f (m + 1) N).map (cN K)
    rw [listF_cast f (m + 1) N]

theorem listF_ext (f g : Nat → R) (h : ∀ t, f t = g t) : ∀ m N, ListRow.listF f m N = ListRow.listF g m N
  | _, 0 => rfl
  | m, N + 1 => by
    show f m :: ListRow.listF f (m + 1) N = g m :: ListRow.listF g (m + 1) N
    rw [h m, listF_ext f g h (m + 1) N]

/-- the first product of a cast list is a cast list -/
def ZN (H : List Nat) (M : Nat) : List Nat := listN (fun t => CertSound.cgcN H H t) 0 (2 * M + 3)

theorem prodL_cast (H : List Nat) (M : Nat) : L1Full.prodL K (H.map (cN K)) M = (ZN H M).map (cN K) := by
  unfold L1Full.prodL ZN
  rw [listF_ext _ (fun t => cN K (CertSound.cgcN H H t)) (fun t => HoggarFalse.cgc_cast K H H t)]
  exact listF_cast K _ 0 _

/-- coefficients of the second product -/
theorem co_Ysq (H : List Nat) (M : Nat) (hH : H.length = M + 2) (n : Nat) :
    co K (FlowStep.Ysq K (H.map (cN K)) M) n = cN K (CertSound.cgcN (ZN H M) (ZN H M) n) := by
  have hZl : (L1Full.prodL K (H.map (cN K)) M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K _ M
  unfold FlowStep.Ysq
  rw [L1Full.co_prodL K _ (2 * M + 1) hZl, prodL_cast K H M]
  exact HoggarFalse.cgc_cast K _ _ n

/-- coefficients of one MK step of a cast list -/
theorem co_mk (H : List Nat) (M : Nat) (hH : H.length = M + 2) (n : Nat) :
    co K (FlowStep.mk K O F (H.map (cN K)) M) n
      = K.mul (pwR K (cN K (CertSound.cgcN (ZN H M) (ZN H M) n)) 4) (pwR K (F.inv (cN K (0 + n + 1))) 3) := by
  unfold FlowStep.mk
  rw [RatioStep.co_decM K O F _ 0 n, co_Ysq K H M hH n]

/-- coefficient of a natural-number list -/
def coN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => coN l k

theorem pw3 (x : R) : pwR K x 3 = K.mul x (K.mul x x) := by
  show K.mul (K.mul (K.mul K.one x) x) x = _; lib_ring

theorem pw4 (x : R) : pwR K x 4 = K.mul (K.mul x x) (K.mul x x) := by
  show K.mul (K.mul (K.mul (K.mul K.one x) x) x) x = _; lib_ring

theorem pw_inv (x : R) (hx : K.mul x (F.inv x) = K.one) : ∀ k, K.mul (pwR K x k) (pwR K (F.inv x) k) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | k + 1 => by
    show K.mul (K.mul (pwR K x k) x) (K.mul (pwR K (F.inv x) k) (F.inv x)) = K.one
    rw [show K.mul (K.mul (pwR K x k) x) (K.mul (pwR K (F.inv x) k) (F.inv x))
      = K.mul (K.mul (pwR K x k) (pwR K (F.inv x) k)) (K.mul x (F.inv x)) by lib_ring, pw_inv x hx k, hx]
    lib_ring

/-- **one rung**: the natural-number cross inequality gives the LR cross inequality at level n -/
theorem rung (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H K2 : List Nat) (M : Nat) (hH : H.length = M + 2)
    (n : Nat)
    (hN : CertSound.cgcN (ZN H M) (ZN H M) (n + 1) ^ 4 * (n + 1) ^ 3 * coN K2 n
        ≤ CertSound.cgcN (ZN H M) (ZN H M) n ^ 4 * (n + 2) ^ 3 * coN K2 (n + 1)) :
    O.le (K.mul (co K (FlowStep.mk K O F (H.map (cN K)) M) (n + 1)) (cN K (coN K2 n)))
      (K.mul (co K (FlowStep.mk K O F (H.map (cN K)) M) n) (cN K (coN K2 (n + 1)))) := by
  rw [co_mk K O F H M hH (n + 1), co_mk K O F H M hH n,
    show 0 + (n + 1) + 1 = n + 2 by lib_nat, show 0 + n + 1 = n + 1 by lib_nat]
  have p1 := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 1) (Nat.le_add_left 1 n)
  have p2 := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 2) (Nat.le_add_left 1 (n + 1))
  have i1 := F.mul_inv _ p1.2
  have i2 := F.mul_inv _ p2.2
  have hP : 1 ≤ (n + 1) ^ 3 * (n + 2) ^ 3 := by lib_nat_le
  have pP := SU2CharExp.pos_of_ge_one K O h1 h10 _ hP
  refine GridQ.cancel K O F (cN K ((n + 1) ^ 3 * (n + 2) ^ 3)) _ _ pP.1 pP.2 ?_
  have le := SU2CharExp.cN_mono K O h1 _ _ hN
  rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K,
    CertSound.cN_pow K, CertSound.cN_pow K, CertSound.cN_pow K, CertSound.cN_pow K] at le
  rw [SU2CharExp.cN_mul K, CertSound.cN_pow K, CertSound.cN_pow K]
  generalize cN K (CertSound.cgcN (ZN H M) (ZN H M) (n + 1)) = A at le ⊢
  generalize cN K (CertSound.cgcN (ZN H M) (ZN H M) n) = B at le ⊢
  generalize cN K (coN K2 n) = k0 at le ⊢
  generalize cN K (coN K2 (n + 1)) = k1 at le ⊢
  generalize cN K (n + 1) = c1 at le i1 ⊢
  generalize cN K (n + 2) = c2 at le i2 ⊢
  have q1 := pw_inv K O F c1 i1 3
  have q2 := pw_inv K O F c2 i2 3
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show K.mul (K.mul (pwR K c1 3) (pwR K c2 3)) (K.mul (K.mul (pwR K A 4) (pwR K (F.inv c2) 3)) k0)
        = K.mul (K.mul (K.mul (pwR K A 4) (pwR K c1 3)) k0) (K.mul (pwR K c2 3) (pwR K (F.inv c2) 3)) by lib_ring, q2]
    lib_ring
  · rw [show K.mul (K.mul (pwR K c1 3) (pwR K c2 3)) (K.mul (K.mul (pwR K B 4) (pwR K (F.inv c1) 3)) k1)
        = K.mul (K.mul (K.mul (pwR K B 4) (pwR K c2 3)) k1) (K.mul (pwR K c1 3) (pwR K (F.inv c1) 3)) by lib_ring, q1]
    lib_ring

/-- the natural-number check of one rung on all levels n < N -/
def rungsOK (H K2 : List Nat) (M : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => rungsOK H K2 M N &&
      Nat.ble (CertSound.cgcN (ZN H M) (ZN H M) (N + 1) ^ 4 * (N + 1) ^ 3 * coN K2 N)
        (CertSound.cgcN (ZN H M) (ZN H M) N ^ 4 * (N + 2) ^ 3 * coN K2 (N + 1))

theorem rungsOK_le (H K2 : List Nat) (M : Nat) : ∀ N, rungsOK H K2 M N = true → ∀ n, n < N →
    CertSound.cgcN (ZN H M) (ZN H M) (n + 1) ^ 4 * (n + 1) ^ 3 * coN K2 n
      ≤ CertSound.cgcN (ZN H M) (ZN H M) n ^ 4 * (n + 2) ^ 3 * coN K2 (n + 1)
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | N + 1, h, n, hn => by
    have h' : rungsOK H K2 M N = true ∧ Nat.ble (CertSound.cgcN (ZN H M) (ZN H M) (N + 1) ^ 4 * (N + 1) ^ 3 * coN K2 N)
        (CertSound.cgcN (ZN H M) (ZN H M) N ^ 4 * (N + 2) ^ 3 * coN K2 (N + 1)) = true := by
      change (rungsOK H K2 M N && _) = true at h
      cases hr : rungsOK H K2 M N with
      | false => rw [hr] at h; exact absurd h (by intro e; cases e)
      | true =>
        rw [hr] at h
        exact ⟨rfl, h⟩
    cases Nat.lt_or_ge n N with
    | inl hl => exact rungsOK_le H K2 M N h'.1 n hl
    | inr hg =>
      have e : n = N := Nat.le_antisymm (Nat.le_of_lt_succ hn) hg
      rw [e]
      exact Nat.le_of_ble_eq_true h'.2

/-- **all rungs**: the kernel check gives the LR cross inequality at every level n < N -/
theorem rungs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H K2 : List Nat) (M N : Nat) (hH : H.length = M + 2)
    (hc : rungsOK H K2 M N = true) (n : Nat) (hn : n < N) :
    O.le (K.mul (co K (FlowStep.mk K O F (H.map (cN K)) M) (n + 1)) (cN K (coN K2 n)))
      (K.mul (co K (FlowStep.mk K O F (H.map (cN K)) M) n) (cN K (coN K2 (n + 1)))) :=
  rung K O F h1 h10 H K2 M hH n (rungsOK_le H K2 M N hc n hn)

/-- the heat list at q = a/b as natural numbers with common denominator b^E -/
def heatN (a b E : Nat) (L : Nat) : List Nat := listN (fun n => (n + 1) * a ^ (n * (n + 2)) * b ^ (E - n * (n + 2))) 0 L

theorem coN_listN (f : Nat → Nat) : ∀ N m j, j < N → coN (listN f m N) j = f (m + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, m, 0, _ => rfl
  | N + 1, m, j + 1, h => by
    show coN (listN f (m + 1) N) j = f (m + (j + 1))
    rw [coN_listN f N (m + 1) j (Nat.lt_of_succ_lt_succ h), show m + 1 + j = m + (j + 1) by lib_nat]

/-- **the real heat list is the cast natural-number list up to the factor b^E**: for q·b = a, n < L, n(n+2) ≤ E -/
theorem heat_scale (q : R) (a b E L n : Nat) (hq : K.mul q (cN K b) = cN K a) (hn : n < L) (hE : n * (n + 2) ≤ E) :
    K.mul (cN K (b ^ E)) (co K (HeatDec.heat K q 0 L) n) = cN K (coN (heatN a b E L) n) := by
  unfold heatN
  rw [coN_listN _ L 0 n hn, SecondRing.co_heat K q L 0 n hn, Nat.zero_add]
  have eE : pwR K (cN K b) E = K.mul (pwR K (cN K b) (E - n * (n + 2))) (pwR K (cN K b) (n * (n + 2))) := by
    rw [← GKS.pwR_add, LibNatSub.sub_add hE]
  rw [CertSound.cN_pow K b E, eE, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, CertSound.cN_pow K a (n * (n + 2)),
    CertSound.cN_pow K b (E - n * (n + 2)), ← hq, HeatDec.pw_mul_pw K]
  lib_ring

theorem one_le_pow (b : Nat) (hb : 1 ≤ b) : ∀ k, 1 ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show 1 ≤ b ^ k * b
    exact Nat.mul_le_mul (one_le_pow b hb k) hb

/-- **one rung, against the real heat list**: if the kernel check holds for H and K2 = heatN a′ b′ E′ L′, then
  mk(H) is below heat q′ (q′b′ = a′) on the first N + 1 characters (cross-ratio form) -/
theorem rung_heat (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (M N : Nat) (hH : H.length = M + 2)
    (q' : R) (a' b' E' L' : Nat) (hb : 1 ≤ b') (hq : K.mul q' (cN K b') = cN K a') (hNL : N < L')
    (hE : N * (N + 2) ≤ E') (hc : rungsOK H (heatN a' b' E' L') M N = true) :
    HeatStepMK.BelowL K O (FlowStep.mk K O F (H.map (cN K)) M) (HeatDec.heat K q' 0 L') N := by
  intro n hn
  have r := rungs K O F h1 h10 H (heatN a' b' E' L') M N hH hc n hn
  have hEn : n * (n + 2) ≤ E' := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_of_lt hn)))) hE
  have hEn1 : (n + 1) * (n + 1 + 2) ≤ E' := Nat.le_trans (Nat.mul_le_mul hn (Nat.succ_le_succ (Nat.succ_le_succ hn))) hE
  have s0 := heat_scale K q' a' b' E' L' n hq (Nat.lt_trans hn hNL) hEn
  have s1 := heat_scale K q' a' b' E' L' (n + 1) hq (Nat.lt_of_le_of_lt hn hNL) hEn1
  rw [← s0, ← s1] at r
  have pb := SU2CharExp.pos_of_ge_one K O h1 h10 (b' ^ E') (one_le_pow b' hb E')
  refine O.pos_cancel _ _ (cN K (b' ^ E')) pb.1 pb.2 ?_
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ r (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- **one rung with margin u = un/ud**: un·Q_{n+1}⁴(n+1)³K2_n ≤ ud·Q_n⁴(n+2)³K2_{n+1} in ℕ gives
  u·(mk_{n+1}·K2_n) ≤ mk_n·K2_{n+1} -/
theorem rungU (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H K2 : List Nat) (M : Nat) (hH : H.length = M + 2)
    (n un ud : Nat) (hud : 1 ≤ ud)
    (hN : un * (CertSound.cgcN (ZN H M) (ZN H M) (n + 1) ^ 4 * (n + 1) ^ 3 * coN K2 n)
        ≤ ud * (CertSound.cgcN (ZN H M) (ZN H M) n ^ 4 * (n + 2) ^ 3 * coN K2 (n + 1))) :
    O.le (K.mul (K.mul (cN K un) (F.inv (cN K ud)))
        (K.mul (co K (FlowStep.mk K O F (H.map (cN K)) M) (n + 1)) (cN K (coN K2 n))))
      (K.mul (co K (FlowStep.mk K O F (H.map (cN K)) M) n) (cN K (coN K2 (n + 1)))) := by
  rw [co_mk K O F H M hH (n + 1), co_mk K O F H M hH n,
    show 0 + (n + 1) + 1 = n + 2 by lib_nat, show 0 + n + 1 = n + 1 by lib_nat]
  have p1 := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 1) (Nat.le_add_left 1 n)
  have p2 := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 2) (Nat.le_add_left 1 (n + 1))
  have pd := SU2CharExp.pos_of_ge_one K O h1 h10 ud hud
  have i1 := F.mul_inv _ p1.2
  have i2 := F.mul_inv _ p2.2
  have id := F.mul_inv _ pd.2
  have hP0 : 1 ≤ (n + 1) ^ 3 * (n + 2) ^ 3 := by lib_nat_le
  have hP : 1 ≤ ud * ((n + 1) ^ 3 * (n + 2) ^ 3) :=
    Nat.le_trans hP0 (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.mul_le_mul_right ((n + 1) ^ 3 * (n + 2) ^ 3) hud))
  have pP := SU2CharExp.pos_of_ge_one K O h1 h10 _ hP
  refine GridQ.cancel K O F (cN K (ud * ((n + 1) ^ 3 * (n + 2) ^ 3))) _ _ pP.1 pP.2 ?_
  have le := SU2CharExp.cN_mono K O h1 _ _ hN
  rw [SU2CharExp.cN_mul K un, SU2CharExp.cN_mul K ud, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K,
    SU2CharExp.cN_mul K, CertSound.cN_pow K, CertSound.cN_pow K, CertSound.cN_pow K, CertSound.cN_pow K] at le
  rw [SU2CharExp.cN_mul K ud, SU2CharExp.cN_mul K, CertSound.cN_pow K, CertSound.cN_pow K]
  generalize cN K (CertSound.cgcN (ZN H M) (ZN H M) (n + 1)) = A at le ⊢
  generalize cN K (CertSound.cgcN (ZN H M) (ZN H M) n) = B at le ⊢
  generalize cN K (coN K2 n) = k0 at le ⊢
  generalize cN K (coN K2 (n + 1)) = k1 at le ⊢
  generalize cN K (n + 1) = c1 at le i1 ⊢
  generalize cN K (n + 2) = c2 at le i2 ⊢
  generalize cN K ud = d at le id ⊢
  generalize cN K un = e at le ⊢
  have q1 := pw_inv K O F c1 i1 3
  have q2 := pw_inv K O F c2 i2 3
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show K.mul (K.mul d (K.mul (pwR K c1 3) (pwR K c2 3)))
        (K.mul (K.mul e (F.inv d)) (K.mul (K.mul (pwR K A 4) (pwR K (F.inv c2) 3)) k0))
        = K.mul (K.mul e (K.mul (K.mul (pwR K A 4) (pwR K c1 3)) k0))
          (K.mul (K.mul d (F.inv d)) (K.mul (pwR K c2 3) (pwR K (F.inv c2) 3))) by lib_ring, id, q2]
    lib_ring
  · rw [show K.mul (K.mul d (K.mul (pwR K c1 3) (pwR K c2 3))) (K.mul (K.mul (pwR K B 4) (pwR K (F.inv c1) 3)) k1)
        = K.mul (K.mul d (K.mul (K.mul (pwR K B 4) (pwR K c2 3)) k1)) (K.mul (pwR K c1 3) (pwR K (F.inv c1) 3)) by lib_ring, q1]
    lib_ring

/-- the natural-number check of one rung with margin un/ud on all levels n < N -/
def rungsOKU (H K2 : List Nat) (M un ud : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => rungsOKU H K2 M un ud N &&
      Nat.ble (un * (CertSound.cgcN (ZN H M) (ZN H M) (N + 1) ^ 4 * (N + 1) ^ 3 * coN K2 N))
        (ud * (CertSound.cgcN (ZN H M) (ZN H M) N ^ 4 * (N + 2) ^ 3 * coN K2 (N + 1)))

theorem rungsOKU_le (H K2 : List Nat) (M un ud : Nat) : ∀ N, rungsOKU H K2 M un ud N = true → ∀ n, n < N →
    un * (CertSound.cgcN (ZN H M) (ZN H M) (n + 1) ^ 4 * (n + 1) ^ 3 * coN K2 n)
      ≤ ud * (CertSound.cgcN (ZN H M) (ZN H M) n ^ 4 * (n + 2) ^ 3 * coN K2 (n + 1))
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | N + 1, h, n, hn => by
    have h' : rungsOKU H K2 M un ud N = true ∧ Nat.ble (un * (CertSound.cgcN (ZN H M) (ZN H M) (N + 1) ^ 4 * (N + 1) ^ 3 * coN K2 N))
        (ud * (CertSound.cgcN (ZN H M) (ZN H M) N ^ 4 * (N + 2) ^ 3 * coN K2 (N + 1))) = true := by
      change (rungsOKU H K2 M un ud N && _) = true at h
      cases hr : rungsOKU H K2 M un ud N with
      | false => rw [hr] at h; exact absurd h (by intro e; cases e)
      | true =>
        rw [hr] at h
        exact ⟨rfl, h⟩
    cases Nat.lt_or_ge n N with
    | inl hl => exact rungsOKU_le H K2 M un ud N h'.1 n hl
    | inr hg =>
      have e : n = N := Nat.le_antisymm (Nat.le_of_lt_succ hn) hg
      rw [e]
      exact Nat.le_of_ble_eq_true h'.2

end HeatLadder

#print axioms HeatLadder.len_listN
#print axioms HeatLadder.listF_cast
#print axioms HeatLadder.listF_ext
#print axioms HeatLadder.prodL_cast
#print axioms HeatLadder.co_Ysq
#print axioms HeatLadder.co_mk
#print axioms HeatLadder.pw3
#print axioms HeatLadder.pw4
#print axioms HeatLadder.pw_inv
#print axioms HeatLadder.rung
#print axioms HeatLadder.rungsOK_le
#print axioms HeatLadder.rungs
#print axioms HeatLadder.coN_listN
#print axioms HeatLadder.heat_scale
#print axioms HeatLadder.one_le_pow
#print axioms HeatLadder.rung_heat
#print axioms HeatLadder.rungU
#print axioms HeatLadder.rungsOKU_le
