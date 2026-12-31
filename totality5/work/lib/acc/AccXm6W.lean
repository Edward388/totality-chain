/-
  lib/acc/AccXm6W.lean — T46 shared library, P vs NP cell 5' (round 1179, MOD_3 over standard MOD_6).
  Standard MOD_6 bottom gates: input multiplicities ws (any natural weights) and a constant c, output
  [sum of w_i x_i + c not 0 mod 6] (gW). Mod 3 the weighted count has an expansion in unit characters (uW, cm_uW),
  its parity is the parity of the odd-weight mask (par_cntW), so every gate has an expansion of length kW n
  (cm_gWE), and so does the count of gates on (cm_cWE).
    xm6_w: s such gates and a top depending on the count of gates on mod 3, computing the second count bit b2 on all
      inputs of even length n, need 2^n <= 1 + K + K^2 + 2 with K = s * kW n, kW n = 2 + 3 (1 + (2n+1) + (2n+1)^2).
  This extends AccXm6Top3.xm6_top3 (0/1 weights, constant 0).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXm6Top3
namespace LibAccXm6W
open LibAccFpDeg LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccSpars LibAccXm3Par LibAccXm6Top3

/-- Weighted count: sum of w_i over the inputs that are on. -/
def cntW : List Nat → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, b :: x => cond b (w + cntW ws x) (cntW ws x)

/-- Odd-weight mask. -/
def oddM : List Nat → List Bool
  | [] => []
  | w :: ws => par w :: oddM ws

theorem len_oddM : ∀ ws : List Nat, (oddM ws).length = ws.length
  | [] => rfl
  | _ :: ws => by show (oddM ws).length + 1 = ws.length + 1; rw [len_oddM ws]

/-- Expansion of the weighted count mod 3. -/
def uW : List Nat → List (List Bool × Int)
  | [] => []
  | w :: ws => (true :: zeros ws.length, -2 * Int.ofNat w) :: (false :: zeros ws.length, 2 * Int.ofNat w) :: lift0 (uW ws)

theorem ok_uW : ∀ ws : List Nat, lenOK ws.length (uW ws)
  | [] => trivial
  | _ :: ws => ⟨congrArg (· + 1) (len_zeros ws.length), congrArg (· + 1) (len_zeros ws.length), ok_lift0 _ _ (ok_uW ws)⟩

theorem len_uW : ∀ ws : List Nat, (uW ws).length = 2 * ws.length
  | [] => rfl
  | _ :: ws => by
    show (lift0 (uW ws)).length + 1 + 1 = 2 * (ws.length + 1)
    rw [len_lift0, len_uW ws]; generalize ws.length = k; lib_nat

theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

theorem cm_uW : ∀ (ws : List Nat) (x : List Bool), ws.length = x.length →
    CongM 3 (Int.ofNat (cntW ws x)) (evL (uW ws) x)
  | [], [], _ => cm_refl 3 0
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | w :: ws, c :: x, h => by
    have ih := cm_uW ws x (Nat.succ.inj h)
    have e : evL (uW (w :: ws)) (c :: x) = -2 * Int.ofNat w * eps (true :: zeros ws.length) (c :: x) +
        (2 * Int.ofNat w * eps (false :: zeros ws.length) (c :: x) + evL (lift0 (uW ws)) (c :: x)) := rfl
    rw [e, evL_lift0]
    cases c
    · show CongM 3 (Int.ofNat (cntW ws x)) (-2 * Int.ofNat w * eps (true :: zeros ws.length) (false :: x) +
        (2 * Int.ofNat w * eps (false :: zeros ws.length) (false :: x) + evL (uW ws) x))
      rw [e_f, e_f, eps_zeros]
      exact cm_trans ih ⟨0, by generalize evL (uW ws) x = z; generalize Int.ofNat w = v; lib_int⟩
    · show CongM 3 (Int.ofNat (w + cntW ws x)) (-2 * Int.ofNat w * eps (true :: zeros ws.length) (true :: x) +
        (2 * Int.ofNat w * eps (false :: zeros ws.length) (true :: x) + evL (uW ws) x))
      rw [e_t1, e_t0, eps_zeros, ofNat_add]
      exact cm_trans (cm_add (cm_refl 3 _) ih) ⟨-(Int.ofNat w), by
        generalize evL (uW ws) x = z; generalize Int.ofNat w = v; lib_int⟩

theorem par_cntW : ∀ (ws : List Nat) (x : List Bool), par (cntW ws x) = ip (oddM ws) x
  | [], _ => rfl
  | _ :: _, [] => rfl
  | w :: ws, b :: x => by
    show par (cond b (w + cntW ws x) (cntW ws x)) = pxor (par w && b) (ip (oddM ws) x)
    rw [← par_cntW ws x]
    cases b
    · cases par w <;> rfl
    · show par (w + cntW ws x) = pxor (par w && true) (par (cntW ws x))
      rw [par_add]; cases par w <;> cases par (cntW ws x) <;> rfl

/-- A standard MOD_6 gate with input multiplicities ws and constant c: the weighted count plus c is not 0 mod 6. -/
def gW (ws : List Nat) (c : Nat) (x : List Bool) : Bool :=
  par (cntW ws x + c) || triB false true true (cntW ws x + c)

/-- Odd part: chi of the odd mask, flipped when c is odd. -/
def oE (ws : List Nat) (c : Nat) : List (List Bool × Int) :=
  cond (par c) [(zeros ws.length, -1), (oddM ws, 2)] [(zeros ws.length, 2), (oddM ws, -2)]

def gWE (ws : List Nat) (c : Nat) : List (List Bool × Int) :=
  let N := expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws)
  oE ws c ++ (N ++ sc (-1) (mulL (oE ws c) N))

theorem ok_oE (ws : List Nat) (c : Nat) : lenOK ws.length (oE ws c) := by
  unfold oE
  cases par c
  · exact ⟨len_zeros _, len_oddM ws, trivial⟩
  · exact ⟨len_zeros _, len_oddM ws, trivial⟩

theorem len_oE (ws : List Nat) (c : Nat) : (oE ws c).length = 2 := by
  unfold oE; cases par c <;> rfl

theorem ok_gWE (ws : List Nat) (c : Nat) : lenOK ws.length (gWE ws c) := by
  have hN := ok_expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws) ⟨len_zeros _, ok_uW ws⟩
  exact ok_app _ _ _ (ok_oE ws c) (ok_app _ _ _ hN (ok_sc _ _ _ (ok_mulL _ _ _ (ok_oE ws c) hN)))

theorem len_gWE (ws : List Nat) (c : Nat) : (gWE ws c).length =
    2 + ((1 + (1 + 2 * ws.length) + (1 + 2 * ws.length) * (1 + 2 * ws.length)) +
      2 * (1 + (1 + 2 * ws.length) + (1 + 2 * ws.length) * (1 + 2 * ws.length))) := by
  show (oE ws c ++ (expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws) ++
    sc (-1) (mulL (oE ws c) (expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws))))).length = _
  rw [len_app, len_app, len_sc, len_mulL, len_expP, len_oE]
  show 2 + ((1 + ((uW ws).length + 1) + ((uW ws).length + 1) * ((uW ws).length + 1)) +
    2 * (1 + ((uW ws).length + 1) + ((uW ws).length + 1) * ((uW ws).length + 1))) = _
  rw [len_uW, Nat.add_comm (2 * ws.length) 1]

theorem cm_odd (ws : List Nat) (c : Nat) (x : List Bool) :
    CongM 3 (bI (par (cntW ws x + c))) (evL (oE ws c) x) := by
  have h2 := two_chi (oddM ws) x
  have hz : eps (zeros ws.length) x = 1 := eps_zeros _ x
  have hc : bI (ip (oddM ws) x) = chi (oddM ws) x := rfl
  rw [par_add, par_cntW]
  unfold oE
  cases par c
  · show CongM 3 (bI (xor (ip (oddM ws) x) false)) (2 * eps (zeros ws.length) x + (-2 * eps (oddM ws) x + 0))
    rw [hz]
    have : bI (xor (ip (oddM ws) x) false) = chi (oddM ws) x := by rw [← hc]; cases ip (oddM ws) x <;> rfl
    rw [this]
    exact ⟨-(chi (oddM ws) x), by
      calc chi (oddM ws) x - (2 * 1 + (-2 * eps (oddM ws) x + 0)) = chi (oddM ws) x - 2 + 2 * eps (oddM ws) x := by lib_int
        _ = chi (oddM ws) x - 2 + (2 - 2 * (2 * chi (oddM ws) x)) := by
          rw [show 2 * eps (oddM ws) x = 2 - 2 * (2 * chi (oddM ws) x) by rw [h2]; lib_int]
        _ = 3 * -(chi (oddM ws) x) := by lib_int⟩
  · show CongM 3 (bI (xor (ip (oddM ws) x) true)) (-1 * eps (zeros ws.length) x + (2 * eps (oddM ws) x + 0))
    rw [hz]
    have : bI (xor (ip (oddM ws) x) true) = 1 - chi (oddM ws) x := by rw [← hc]; cases ip (oddM ws) x <;> rfl
    rw [this]
    exact ⟨chi (oddM ws) x, by
      calc 1 - chi (oddM ws) x - (-1 * 1 + (2 * eps (oddM ws) x + 0)) = 2 - chi (oddM ws) x - 2 * eps (oddM ws) x := by lib_int
        _ = 2 - chi (oddM ws) x - (2 - 2 * (2 * chi (oddM ws) x)) := by
          rw [show 2 * eps (oddM ws) x = 2 - 2 * (2 * chi (oddM ws) x) by rw [h2]; lib_int]
        _ = 3 * chi (oddM ws) x := by lib_int⟩

theorem cm_gWE (ws : List Nat) (c : Nat) (x : List Bool) (h : ws.length = x.length) :
    CongM 3 (bI (gW ws c x)) (evL (gWE ws c) x) := by
  have hO := ok_oE ws c
  have hU : lenOK ws.length ((zeros ws.length, Int.ofNat c) :: uW ws) := ⟨len_zeros _, ok_uW ws⟩
  have hN := ok_expP ws.length 0 1 1 _ hU
  have ev : evL (gWE ws c) x = evL (oE ws c) x + (evL (expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws)) x +
      (-1) * (evL (oE ws c) x * evL (expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws)) x)) := by
    show evL (oE ws c ++ (expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws) ++
      sc (-1) (mulL (oE ws c) (expP ws.length 0 1 1 ((zeros ws.length, Int.ofNat c) :: uW ws))))) x = _
    rw [evL_app, evL_app, evL_sc, evL_mulL _ x _ _ hO hN]
  rw [ev]
  apply cm_or
  · exact cm_odd ws c x
  · rw [evL_expP _ _ _ _ _ hU, triB_I]
    refine cm_trans (lag 0 1 1 _) (cm_poly3 0 1 1 ?_)
    have e : evL ((zeros ws.length, Int.ofNat c) :: uW ws) x = Int.ofNat c * eps (zeros ws.length) x + evL (uW ws) x := rfl
    rw [e, eps_zeros, ofNat_add]
    have := cm_add (cm_uW ws x h) (cm_refl 3 (Int.ofNat c))
    exact cm_trans this ⟨0, by generalize evL (uW ws) x = z; generalize Int.ofNat c = v; lib_int⟩

/-- A list of standard MOD_6 gates (multiplicities, constant). -/
def cntGW : List (List Nat × Nat) → List Bool → Nat
  | [], _ => 0
  | (ws, c) :: G, x => cond (gW ws c x) (cntGW G x + 1) (cntGW G x)

def cWE : List (List Nat × Nat) → List (List Bool × Int)
  | [] => []
  | (ws, c) :: G => gWE ws c ++ cWE G

def allW (n : Nat) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => ws.length = n ∧ allW n G

theorem ok_cWE (n : Nat) : ∀ G, allW n G → lenOK n (cWE G)
  | [], _ => trivial
  | (ws, c) :: G, h => ok_app n _ _ (h.1 ▸ ok_gWE ws c) (ok_cWE n G h.2)

theorem cm_cWE (n : Nat) (x : List Bool) (hx : x.length = n) :
    ∀ G, allW n G → CongM 3 (Int.ofNat (cntGW G x)) (evL (cWE G) x)
  | [], _ => cm_refl 3 0
  | (ws, c) :: G, h => by
    have ih := cm_cWE n x hx G h.2
    have hg := cm_gWE ws c x (by rw [h.1, hx])
    have e2 : Int.ofNat (cntGW ((ws, c) :: G) x) = bI (gW ws c x) + Int.ofNat (cntGW G x) := by
      show Int.ofNat (cond (gW ws c x) (cntGW G x + 1) (cntGW G x)) = cond (gW ws c x) 1 0 + Int.ofNat (cntGW G x)
      cases gW ws c x
      · show Int.ofNat (cntGW G x) = 0 + Int.ofNat (cntGW G x); generalize Int.ofNat (cntGW G x) = z; lib_int
      · show Int.ofNat (cntGW G x) + 1 = 1 + Int.ofNat (cntGW G x); generalize Int.ofNat (cntGW G x) = z; lib_int
    rw [e2]
    show CongM 3 _ (evL (gWE ws c ++ cWE G) x)
    rw [evL_app]
    exact cm_add hg ih

def kW (n : Nat) : Nat :=
  2 + ((1 + (1 + 2 * n) + (1 + 2 * n) * (1 + 2 * n)) + 2 * (1 + (1 + 2 * n) + (1 + 2 * n) * (1 + 2 * n)))

theorem len_cWE (n : Nat) : ∀ G, allW n G → (cWE G).length = G.length * kW n
  | [], _ => (Nat.zero_mul _).symm
  | (ws, c) :: G, h => by
    have hg : (gWE ws c).length = kW n := by rw [len_gWE, h.1]; rfl
    show (gWE ws c ++ cWE G).length = (G.length + 1) * kW n
    rw [len_app, hg, len_cWE n G h.2, Nat.succ_mul, Nat.add_comm (G.length * kW n)]

/-- **MOD_3 over standard MOD_6.** s MOD_6 bottom gates with any multiplicities and constants, top a_(c mod 3).
    If this computes b2 on all inputs of even length n, then 2^n <= 1 + K + K^2 + 2 with K = s * kW n,
    kW n = 2 + 3 (1 + (2n+1) + (2n+1)^2). -/
theorem xm6_w (n : Nat) (hn : par n = false) (G : List (List Nat × Nat)) (hG : allW n G) (a0 a1 a2 : Bool)
    (hc : ∀ x, x.length = n → bI (triB a0 a1 a2 (cntGW G x)) = get4 base (cntB x)) :
    2 ^ n ≤ 1 + G.length * kW n + G.length * kW n * (G.length * kW n) + 2 := by
  rw [← len_cWE n G hG, ← len_expP n (bI a0) (bI a1) (bI a2) (cWE G)]
  refine spars_bound n (fun x => get4 base (cntB x)) (expP n (bI a0) (bI a1) (bI a2) (cWE G))
    (ok_expP n _ _ _ _ (ok_cWE n G hG)) ?_ (zeros n) (zeros n) (len_zeros n) (len_zeros n) ?_
  · intro x hx
    rw [evL_expP n _ _ _ _ (ok_cWE n G hG) x, ← hc x hx, triB_I]
    exact cm_trans (lag _ _ _ (cntGW G x)) (cm_poly3 _ _ _ (cm_cWE n x hx G hG))
  · intro m hm h1 _
    have h1' : eqB (zeros m.length) m = false := by rw [hm]; exact h1
    have := b2_walsh3 m (by rw [hm]; exact hn) (cntT_ne0 m h1')
    rw [hm] at this
    exact this

end LibAccXm6W

#print axioms LibAccXm6W.xm6_w
#print axioms LibAccXm6W.len_cWE
#print axioms LibAccXm6W.cm_cWE
#print axioms LibAccXm6W.ok_cWE
#print axioms LibAccXm6W.cm_gWE
#print axioms LibAccXm6W.cm_odd
#print axioms LibAccXm6W.len_gWE
#print axioms LibAccXm6W.ok_gWE
#print axioms LibAccXm6W.len_oE
#print axioms LibAccXm6W.ok_oE
#print axioms LibAccXm6W.par_cntW
#print axioms LibAccXm6W.cm_uW
#print axioms LibAccXm6W.ofNat_add
#print axioms LibAccXm6W.len_uW
#print axioms LibAccXm6W.ok_uW
#print axioms LibAccXm6W.len_oddM
