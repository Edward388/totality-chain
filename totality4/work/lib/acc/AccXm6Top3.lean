/-
  lib/acc/AccXm6Top3.lean — T46 shared library, P vs NP cell 5' (round 1178, W66 with a MOD_3-only top).
  Depth-2 circuits with s genuine MOD_6 bottom gates g_S(x) = [|S ∩ x| not 0 mod 6] and a top a_(c mod 3), c the
  number of gates on. Mod 3, x_i = 2 - 2 eps_i, so |S ∩ x| has an expansion in unit characters (uS, cm_uS);
  g_S = odd_S + nz3_S - odd_S nz3_S with nz3 = (count)^2 (Lagrange, lag), giving an expansion gE of each gate
  (cm_gE) and cE of the count (cm_cE); the top is a degree-2 polynomial of the count (expP).
    xm6_top3: if such a circuit computes the second count bit b2 on all inputs of even length n, then
      2^n <= 1 + |cE| + |cE|^2 + 2 (with AccB2Walsh.b2_walsh3 and AccSpars.spars_bound);
    xm6_top3N: numeric form with |cE| <= s (2 + 3 (1 + 2n + 4n^2)), so s >= 2^(n/2) / (12 n^2 + 6 n + 5) roughly.
  Bottom gates may have any fan-in.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXm3Par
namespace LibAccXm6Top3
open LibAccFpDeg LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccSpars LibAccXm3Par

/-- |S ∩ x|. -/
def cntS : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | b :: S, c :: x => cond (b && c) (cntS S x + 1) (cntS S x)

def lift0 : List (List Bool × Int) → List (List Bool × Int)
  | [] => []
  | (T, c) :: L => (false :: T, c) :: lift0 L

theorem evL_lift0 (c : Bool) (x : List Bool) : ∀ L, evL (lift0 L) (c :: x) = evL L x
  | [] => rfl
  | (T, a) :: L => by
    show a * eps (false :: T) (c :: x) + evL (lift0 L) (c :: x) = a * eps T x + evL L x
    rw [evL_lift0 c x L]
    cases c
    · rw [e_f]
    · rw [e_t0]

theorem ok_lift0 (n : Nat) : ∀ L, lenOK n L → lenOK (n + 1) (lift0 L)
  | [], _ => trivial
  | (_, _) :: L, h => ⟨congrArg (· + 1) h.1, ok_lift0 n L h.2⟩

theorem len_lift0 : ∀ L, (lift0 L).length = L.length
  | [] => rfl
  | (_, _) :: L => by show (lift0 L).length + 1 = L.length + 1; rw [len_lift0 L]

/-- Expansion of |S ∩ x| mod 3 by unit characters: x_i = 2 - 2 eps_i (mod 3). -/
def uS : List Bool → List (List Bool × Int)
  | [] => []
  | b :: S => cond b ((true :: zeros S.length, -2) :: (false :: zeros S.length, 2) :: lift0 (uS S)) (lift0 (uS S))

theorem ok_uS : ∀ S : List Bool, lenOK S.length (uS S)
  | [] => trivial
  | true :: S => ⟨congrArg (· + 1) (len_zeros S.length), congrArg (· + 1) (len_zeros S.length), ok_lift0 _ _ (ok_uS S)⟩
  | false :: S => ok_lift0 _ _ (ok_uS S)

theorem len_uS_le : ∀ S : List Bool, (uS S).length ≤ 2 * S.length
  | [] => Nat.le_refl 0
  | true :: S => by
    show (lift0 (uS S)).length + 1 + 1 ≤ 2 * (S.length + 1)
    rw [len_lift0]
    have h := len_uS_le S
    have e : 2 * (S.length + 1) = 2 * S.length + 1 + 1 := by generalize S.length = k; lib_nat
    rw [e]
    exact Nat.succ_le_succ (Nat.succ_le_succ h)
  | false :: S => by
    show (lift0 (uS S)).length ≤ 2 * (S.length + 1)
    rw [len_lift0]
    exact Nat.le_trans (len_uS_le S) (Nat.mul_le_mul_left 2 (Nat.le_succ _))

theorem cm_uS : ∀ (S x : List Bool), S.length = x.length → CongM 3 (Int.ofNat (cntS S x)) (evL (uS S) x)
  | [], [], _ => cm_refl 3 0
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: S, c :: x, h => by
    show CongM 3 (Int.ofNat (cntS S x)) (evL (lift0 (uS S)) (c :: x))
    rw [evL_lift0]; exact cm_uS S x (Nat.succ.inj h)
  | true :: S, c :: x, h => by
    have ih := cm_uS S x (Nat.succ.inj h)
    have e : evL (uS (true :: S)) (c :: x) = -2 * eps (true :: zeros S.length) (c :: x) +
        (2 * eps (false :: zeros S.length) (c :: x) + evL (lift0 (uS S)) (c :: x)) := rfl
    rw [e, evL_lift0]
    cases c
    · show CongM 3 (Int.ofNat (cntS S x)) (-2 * eps (true :: zeros S.length) (false :: x) +
        (2 * eps (false :: zeros S.length) (false :: x) + evL (uS S) x))
      rw [e_f, e_f, eps_zeros]
      exact cm_trans ih ⟨0, by generalize evL (uS S) x = z; lib_int⟩
    · show CongM 3 (Int.ofNat (cntS S x) + 1) (-2 * eps (true :: zeros S.length) (true :: x) +
        (2 * eps (false :: zeros S.length) (true :: x) + evL (uS S) x))
      rw [e_t1, e_t0, eps_zeros]
      exact cm_trans (cm_add ih (cm_refl 3 1)) ⟨-1, by generalize evL (uS S) x = z; lib_int⟩

theorem ip_par : ∀ (S x : List Bool), ip S x = par (cntS S x)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: S, c :: x => by
    show pxor (b && c) (ip S x) = par (cond (b && c) (cntS S x + 1) (cntS S x))
    rw [ip_par S x]
    cases b && c <;> rfl

/-- Generic degree-2 polynomial of an expansion. -/
def expP (n : Nat) (A0 A1 A2 : Int) (L : List (List Bool × Int)) : List (List Bool × Int) :=
  (zeros n, A0) :: (sc (2 * A1 + A2) L ++ sc (-A0 + 2 * A1 + 2 * A2) (mulL L L))

theorem evL_expP (n : Nat) (A0 A1 A2 : Int) (L : List (List Bool × Int)) (h : lenOK n L) (x : List Bool) :
    evL (expP n A0 A1 A2 L) x = poly3 A0 A1 A2 (evL L x) := by
  show A0 * eps (zeros n) x + evL (sc (2 * A1 + A2) L ++ sc (-A0 + 2 * A1 + 2 * A2) (mulL L L)) x = _
  rw [eps_zeros, evL_app, evL_sc, evL_sc, evL_mulL n x _ _ h h]
  unfold poly3
  generalize evL L x = v
  lib_int

theorem ok_expP (n : Nat) (A0 A1 A2 : Int) (L : List (List Bool × Int)) (h : lenOK n L) : lenOK n (expP n A0 A1 A2 L) :=
  ⟨len_zeros n, ok_app n _ _ (ok_sc n _ _ h) (ok_sc n _ _ (ok_mulL n _ _ h h))⟩

theorem len_expP (n : Nat) (A0 A1 A2 : Int) (L : List (List Bool × Int)) :
    (expP n A0 A1 A2 L).length = 1 + L.length + L.length * L.length := by
  show (sc (2 * A1 + A2) L ++ sc (-A0 + 2 * A1 + 2 * A2) (mulL L L)).length + 1 = _
  rw [len_app, len_sc, len_sc, len_mulL]
  generalize L.length = k
  lib_nat

/-- A MOD_6 gate: |S ∩ x| is not 0 mod 6, i.e. odd or not 0 mod 3. -/
def g6 (S x : List Bool) : Bool := par (cntS S x) || triB false true true (cntS S x)

/-- Expansion of one MOD_6 gate: odd + nz3 - odd * nz3. -/
def gE (S : List Bool) : List (List Bool × Int) :=
  let O : List (List Bool × Int) := [(zeros S.length, 2), (S, -2)]
  let N := expP S.length 0 1 1 (uS S)
  O ++ (N ++ sc (-1) (mulL O N))

theorem ok_gE (S : List Bool) : lenOK S.length (gE S) := by
  have hO : lenOK S.length [(zeros S.length, 2), (S, -2)] := ⟨len_zeros _, rfl, trivial⟩
  have hN := ok_expP S.length 0 1 1 (uS S) (ok_uS S)
  exact ok_app _ _ _ hO (ok_app _ _ _ hN (ok_sc _ _ _ (ok_mulL _ _ _ hO hN)))

theorem len_gE (S : List Bool) : (gE S).length =
    2 + ((expP S.length 0 1 1 (uS S)).length + 2 * (expP S.length 0 1 1 (uS S)).length) := by
  show ([(zeros S.length, 2), (S, -2)] ++ (expP S.length 0 1 1 (uS S) ++
    sc (-1) (mulL [(zeros S.length, 2), (S, -2)] (expP S.length 0 1 1 (uS S))))).length = _
  rw [len_app, len_app, len_sc, len_mulL]
  rfl

theorem cm_or (a b : Bool) (A B : Int) (ha : CongM 3 (bI a) A) (hb : CongM 3 (bI b) B) :
    CongM 3 (bI (a || b)) (A + (B + (-1) * (A * B))) := by
  have e : bI (a || b) = bI a + (bI b + (-1) * (bI a * bI b)) := by cases a <;> cases b <;> rfl
  rw [e]
  exact cm_add ha (cm_add hb (cm_mul (cm_refl 3 (-1)) (cm_mul ha hb)))

theorem cm_gE (S x : List Bool) (h : S.length = x.length) : CongM 3 (bI (g6 S x)) (evL (gE S) x) := by
  have hO : lenOK S.length [(zeros S.length, 2), (S, -2)] := ⟨len_zeros _, rfl, trivial⟩
  have hN := ok_expP S.length 0 1 1 (uS S) (ok_uS S)
  have ev : evL (gE S) x = evL [(zeros S.length, 2), (S, -2)] x + (evL (expP S.length 0 1 1 (uS S)) x +
      (-1) * (evL [(zeros S.length, 2), (S, -2)] x * evL (expP S.length 0 1 1 (uS S)) x)) := by
    show evL ([(zeros S.length, 2), (S, -2)] ++ (expP S.length 0 1 1 (uS S) ++
      sc (-1) (mulL [(zeros S.length, 2), (S, -2)] (expP S.length 0 1 1 (uS S))))) x = _
    rw [evL_app, evL_app, evL_sc, evL_mulL _ x _ _ hO hN]
  rw [ev]
  apply cm_or
  · have h2 := two_chi S x
    have e1 : evL [(zeros S.length, 2), (S, -2)] x = 2 * 1 + (-2 * eps S x + 0) := by
      show 2 * eps (zeros S.length) x + (-2 * eps S x + 0) = _
      rw [eps_zeros]
    rw [e1]
    have e2 : bI (par (cntS S x)) = chi S x := by rw [← ip_par]; rfl
    rw [e2]
    exact ⟨-(chi S x), by
      calc chi S x - (2 * 1 + (-2 * eps S x + 0)) = chi S x - 2 + 2 * eps S x := by lib_int
        _ = chi S x - 2 + (2 - 2 * (2 * chi S x)) := by
          rw [show 2 * eps S x = 2 - 2 * (2 * chi S x) by rw [h2]; lib_int]
        _ = 3 * -(chi S x) := by lib_int⟩
  · rw [evL_expP _ _ _ _ _ (ok_uS S), triB_I]
    exact cm_trans (lag 0 1 1 (cntS S x)) (cm_poly3 0 1 1 (cm_uS S x h))

/-- Count of MOD_6 gates on, and its expansion. -/
def cntG : List (List Bool) → List Bool → Nat
  | [], _ => 0
  | S :: Ss, x => cond (g6 S x) (cntG Ss x + 1) (cntG Ss x)

def cE : List (List Bool) → List (List Bool × Int)
  | [] => []
  | S :: Ss => gE S ++ cE Ss

theorem ok_cE (n : Nat) : ∀ Ss, allLen n Ss → lenOK n (cE Ss)
  | [], _ => trivial
  | S :: Ss, h => ok_app n _ _ (h.1 ▸ ok_gE S) (ok_cE n Ss h.2)

theorem cm_cE (n : Nat) (x : List Bool) (hx : x.length = n) :
    ∀ Ss, allLen n Ss → CongM 3 (Int.ofNat (cntG Ss x)) (evL (cE Ss) x)
  | [], _ => cm_refl 3 0
  | S :: Ss, h => by
    have ih := cm_cE n x hx Ss h.2
    have hg := cm_gE S x (by rw [h.1, hx])
    have e2 : Int.ofNat (cntG (S :: Ss) x) = bI (g6 S x) + Int.ofNat (cntG Ss x) := by
      show Int.ofNat (cond (g6 S x) (cntG Ss x + 1) (cntG Ss x)) = cond (g6 S x) 1 0 + Int.ofNat (cntG Ss x)
      cases g6 S x
      · show Int.ofNat (cntG Ss x) = 0 + Int.ofNat (cntG Ss x); generalize Int.ofNat (cntG Ss x) = z; lib_int
      · show Int.ofNat (cntG Ss x) + 1 = 1 + Int.ofNat (cntG Ss x); generalize Int.ofNat (cntG Ss x) = z; lib_int
    rw [e2]
    show CongM 3 _ (evL (gE S ++ cE Ss) x)
    rw [evL_app]
    exact cm_add hg ih

theorem cntT_ne0 : ∀ (m : List Bool), eqB (zeros m.length) m = false → 1 ≤ cntT m
  | [], h => Bool.noConfusion h
  | true :: m, _ => Nat.succ_le_succ (Nat.zero_le (cntT m))
  | false :: m, h => cntT_ne0 m h

/-- **MOD_3-top bound.** s MOD_6 bottom gates (masks Ss), top a_(c mod 3) with c the number of gates on. If this
    computes b2 on all inputs of even length n, then 2^n <= |expP (cE Ss)| + 2. -/
theorem xm6_top3 (n : Nat) (hn : par n = false) (Ss : List (List Bool)) (hS : allLen n Ss) (a0 a1 a2 : Bool)
    (hc : ∀ x, x.length = n → bI (triB a0 a1 a2 (cntG Ss x)) = get4 base (cntB x)) :
    2 ^ n ≤ 1 + (cE Ss).length + (cE Ss).length * (cE Ss).length + 2 := by
  rw [← len_expP n (bI a0) (bI a1) (bI a2) (cE Ss)]
  refine spars_bound n (fun x => get4 base (cntB x)) (expP n (bI a0) (bI a1) (bI a2) (cE Ss))
    (ok_expP n _ _ _ _ (ok_cE n Ss hS)) ?_ (zeros n) (zeros n) (len_zeros n) (len_zeros n) ?_
  · intro x hx
    rw [evL_expP n _ _ _ _ (ok_cE n Ss hS) x, ← hc x hx, triB_I]
    exact cm_trans (lag _ _ _ (cntG Ss x)) (cm_poly3 _ _ _ (cm_cE n x hx Ss hS))
  · intro m hm h1 _
    have h1' : eqB (zeros m.length) m = false := by rw [hm]; exact h1
    have := b2_walsh3 m (by rw [hm]; exact hn) (cntT_ne0 m h1')
    rw [hm] at this
    exact this

def eB (n : Nat) : Nat := 1 + 2 * n + 2 * n * (2 * n)
def kG (n : Nat) : Nat := 2 + (eB n + 2 * eB n)

theorem len_gE_le (S : List Bool) : (gE S).length ≤ kG S.length := by
  rw [len_gE, len_expP]
  have hu := len_uS_le S
  have hE : 1 + (uS S).length + (uS S).length * (uS S).length ≤ eB S.length :=
    Nat.add_le_add (Nat.add_le_add_left hu 1) (Nat.mul_le_mul hu hu)
  exact Nat.add_le_add_left (Nat.add_le_add hE (Nat.mul_le_mul_left 2 hE)) 2

theorem len_cE_le (n : Nat) : ∀ Ss, allLen n Ss → (cE Ss).length ≤ Ss.length * kG n
  | [], _ => Nat.zero_le _
  | S :: Ss, h => by
    show (gE S ++ cE Ss).length ≤ (Ss.length + 1) * kG n
    rw [len_app, Nat.succ_mul, Nat.add_comm (Ss.length * kG n)]
    have h1 := len_gE_le S
    rw [h.1] at h1
    exact Nat.add_le_add h1 (len_cE_le n Ss h.2)

/-- **Numeric form.** With K = s * (2 + 3 (1 + 2n + 4n^2)): 2^n <= 1 + K + K^2 + 2. -/
theorem xm6_top3N (n : Nat) (hn : par n = false) (Ss : List (List Bool)) (hS : allLen n Ss) (a0 a1 a2 : Bool)
    (hc : ∀ x, x.length = n → bI (triB a0 a1 a2 (cntG Ss x)) = get4 base (cntB x)) :
    2 ^ n ≤ 1 + Ss.length * kG n + Ss.length * kG n * (Ss.length * kG n) + 2 := by
  have h := xm6_top3 n hn Ss hS a0 a1 a2 hc
  have hk := len_cE_le n Ss hS
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hk 1) (Nat.mul_le_mul hk hk)) 2)

end LibAccXm6Top3

#print axioms LibAccXm6Top3.xm6_top3
#print axioms LibAccXm6Top3.xm6_top3N
#print axioms LibAccXm6Top3.len_cE_le
#print axioms LibAccXm6Top3.len_gE_le
#print axioms LibAccXm6Top3.cm_cE
#print axioms LibAccXm6Top3.ok_cE
#print axioms LibAccXm6Top3.cm_gE
#print axioms LibAccXm6Top3.len_gE
#print axioms LibAccXm6Top3.ok_gE
#print axioms LibAccXm6Top3.cm_or
#print axioms LibAccXm6Top3.evL_expP
#print axioms LibAccXm6Top3.ok_expP
#print axioms LibAccXm6Top3.len_expP
#print axioms LibAccXm6Top3.ip_par
#print axioms LibAccXm6Top3.cm_uS
#print axioms LibAccXm6Top3.len_uS_le
#print axioms LibAccXm6Top3.ok_uS
#print axioms LibAccXm6Top3.evL_lift0
#print axioms LibAccXm6Top3.ok_lift0
#print axioms LibAccXm6Top3.len_lift0
#print axioms LibAccXm6Top3.cntT_ne0
