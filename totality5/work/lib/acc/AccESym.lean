import lib.acc.AccCW4
import lib.acc.AccWalshCount5
/-
  lib/acc/AccESym.lean — T46 shared library, P vs NP cell 5' (round 320, wall W50a). Elementary symmetric
  polynomials in squares as term lists (AccCW1 terms): esL N m = e_m(x_0^2, …, x_{N-1}^2), every term of length
  exactly m (len_es; posL for m ≥ 1), and for x ∈ {0,1,2}^N, e_m ≡ C(|supp x|, m) (mod 3) (es_ch), where
  |supp x| = #{j < N : x_j ≠ 0} (cntNZ).
    consAll, esL, evL_cons, lenEq, lenEq_app, lenEq_cons, len_es, lenEq_le, lenEq_pos, cntNZ, sq_one, cong2,
    evL_appnil, es_ch
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccESym
open LibMod
open LibAccMod2Affine (sw)
open LibAccCW1 (prodL evT evL)
open LibAccCW2 (appL evL_app lenLe)
open LibAccCW3 (Box)
open LibAccCW4 (posL)
open LibAccWalshCount5 (ch ch_zero)

/-- multiply every term by x_N^2. -/
def consAll (N : Nat) : List (Prod Nat (List Nat)) → List (Prod Nat (List Nat))
  | [] => []
  | t :: ts => (t.1, N :: t.2) :: consAll N ts

/-- e_m(x_0^2, …, x_{N-1}^2). -/
def esL : Nat → Nat → List (Prod Nat (List Nat))
  | 0 => fun m => match m with
    | 0 => [(1, [])]
    | _ + 1 => []
  | N + 1 => fun m => match m with
    | 0 => appL (esL N 0) []
    | m + 1 => appL (esL N (m + 1)) (consAll N (esL N m))

theorem evL_cons (N : Nat) (x : Nat → Nat) : ∀ ts, evL (consAll N ts) x = x N * x N * evL ts x
  | [] => (Nat.mul_zero _).symm
  | t :: ts => by
    show t.1 * (x N * x N * prodL x t.2) + evL (consAll N ts) x = x N * x N * (t.1 * prodL x t.2 + evL ts x)
    rw [evL_cons N x ts]
    generalize x N * x N = a; generalize prodL x t.2 = p; generalize evL ts x = e; generalize t.1 = c
    lib_nat

def lenEq (m : Nat) : List (Prod Nat (List Nat)) → Prop
  | [] => True
  | t :: ts => t.2.length = m ∧ lenEq m ts

theorem lenEq_app (m : Nat) : ∀ ts us, lenEq m ts → lenEq m us → lenEq m (appL ts us)
  | [], _, _, h => h
  | _ :: ts, us, ⟨h1, h2⟩, h => ⟨h1, lenEq_app m ts us h2 h⟩

theorem lenEq_cons (N m : Nat) : ∀ ts, lenEq m ts → lenEq (m + 1) (consAll N ts)
  | [], _ => trivial
  | _ :: ts, ⟨h1, h2⟩ => ⟨by show _ + 1 = m + 1; rw [h1], lenEq_cons N m ts h2⟩

theorem len_es : ∀ N m, lenEq m (esL N m)
  | 0, 0 => ⟨rfl, trivial⟩
  | 0, _ + 1 => trivial
  | N + 1, 0 => lenEq_app 0 _ _ (len_es N 0) trivial
  | N + 1, m + 1 => lenEq_app (m + 1) _ _ (len_es N (m + 1)) (lenEq_cons N m _ (len_es N m))

theorem lenEq_le (m : Nat) : ∀ ts, lenEq m ts → lenLe m ts
  | [], _ => trivial
  | _ :: ts, ⟨h1, h2⟩ => ⟨by rw [h1]; exact Nat.le_refl m, lenEq_le m ts h2⟩

theorem lenEq_pos (m : Nat) (hm : 0 < m) : ∀ ts, lenEq m ts → posL ts
  | [], _ => trivial
  | _ :: ts, ⟨h1, h2⟩ => ⟨by rw [h1]; exact hm, lenEq_pos m hm ts h2⟩

/-- #{j < N : x_j ≠ 0}. -/
def cntNZ (x : Nat → Nat) (N : Nat) : Nat := sw (fun _ => 1) (fun j => !Nat.beq (x j) 0) N

theorem sq_one (u : Nat) (hu : u ≤ 2) (hn : Nat.beq u 0 = false) : md 3 (u * u) = 1 := by
  match u, hu with
  | 0, _ => exact Bool.noConfusion hn
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, h => exact absurd (Nat.lt_succ_of_le h) (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem cong2 (a b a' b' : Nat) (ha : md 3 a = md 3 a') (hb : md 3 b = md 3 b') : md 3 (a + b) = md 3 (a' + b') := by
  rw [md_add (by decide : 0 < 3) a b, ha, hb, ← md_add (by decide : 0 < 3) a' b']

theorem evL_appnil (ts : List (Prod Nat (List Nat))) (x : Nat → Nat) : evL (appL ts []) x = evL ts x := by
  rw [evL_app]; rfl

/-- **e_m(x_0^2, …, x_{N-1}^2) ≡ C(|supp x|, m) (mod 3) on {0,1,2}^N.** -/
theorem es_ch (x : Nat → Nat) (hx : Box x) : ∀ N m, md 3 (evL (esL N m) x) = md 3 (ch (cntNZ x N) m)
  | 0, 0 => rfl
  | 0, m + 1 => rfl
  | N + 1, 0 => by
    show md 3 (evL (appL (esL N 0) []) x) = md 3 (ch (cntNZ x (N + 1)) 0)
    rw [evL_appnil, es_ch x hx N 0, ch_zero, ch_zero]
  | N + 1, m + 1 => by
    show md 3 (evL (appL (esL N (m + 1)) (consAll N (esL N m))) x)
      = md 3 (ch (cntNZ x N + cond (!Nat.beq (x N) 0) 1 0) (m + 1))
    rw [evL_app, evL_cons]
    cases hb : Nat.beq (x N) 0
    · show md 3 (evL (esL N (m + 1)) x + x N * x N * evL (esL N m) x) = md 3 (ch (cntNZ x N + 1) (m + 1))
      rw [show ch (cntNZ x N + 1) (m + 1) = ch (cntNZ x N) m + ch (cntNZ x N) (m + 1) from rfl, Nat.add_comm (ch _ m)]
      refine cong2 _ _ _ _ (es_ch x hx N (m + 1)) ?_
      rw [md_mul (by decide : 0 < 3), sq_one (x N) (hx N) hb, es_ch x hx N m, Nat.one_mul, md_md (by decide : 0 < 3)]
    · have e : x N = 0 := Nat.eq_of_beq_eq_true hb
      show md 3 (evL (esL N (m + 1)) x + x N * x N * evL (esL N m) x) = md 3 (ch (cntNZ x N + 0) (m + 1))
      rw [e, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      exact es_ch x hx N (m + 1)

end LibAccESym

#print axioms LibAccESym.evL_cons
#print axioms LibAccESym.lenEq_app
#print axioms LibAccESym.lenEq_cons
#print axioms LibAccESym.len_es
#print axioms LibAccESym.lenEq_le
#print axioms LibAccESym.lenEq_pos
#print axioms LibAccESym.sq_one
#print axioms LibAccESym.cong2
#print axioms LibAccESym.evL_appnil
#print axioms LibAccESym.es_ch
