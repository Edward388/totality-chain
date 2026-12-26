/-
  T330 piece 3170. found/Pnp3170 -- H67 route (i), MagU piece MU3c-28b-6q: every query element of a loop state lies in
  the domain. A seed of seedL tr M is tr m for some m < M (mem_seedL). A round input whose point list ps and candidate
  y' all have pow2 length |T| is in QIn (qin_of). So for a loop value y with y.2 = revL ps, the seed table context, M
  seeds with M <= |gs| and selS gs m the code of g m, every query element enc (enc (enc (code y) cR) y') (enc x []) with
  y' a candidate and x a seed lies in D0 (d0_state).
    * mem_seedL, qin_of, d0_state.
  CIC dependence: none.
-/
import found.Pnp3168
namespace Found.Pnp3170
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3108 (revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (D0)
open Found.Pnp3168 (d0_of)
open Found.Pnp2643 (mem_app_inv)

theorem mem_seedL : forall (M : Nat) (x : List Bool), List.Mem x (seedL tr M) -> Exists fun m : Nat => m < M /\ x = tr m
  | 0, _, h => nomatch h
  | M + 1, x, h => by
    cases mem_app_inv x (seedL tr M) [tr M] h with
    | inl h1 =>
      have ⟨m, hm, e⟩ := mem_seedL M x h1
      exact ⟨m, Nat.le_trans hm (Nat.le_succ M), e⟩
    | inr h2 =>
      cases h2 with
      | head _ => exact ⟨M, Nat.le_refl _, rfl⟩
      | tail _ h3 => exact nomatch h3

/-- **a round input with points of the right length is in QIn.** -/
theorem qin_of (m n L l : Nat) (c'' y T : List Bool) (ps : List (List Bool))
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length) (hy : pow2 y.length = T.length) :
    QIn (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) :=
  ⟨m, n, L, l, c'', y, T, ps, rfl, Found.Pnp3158.lenT_of T.length (ps ++ [y]) (fun q hq => by
    cases mem_app_inv q ps [y] hq with
    | inl h1 => exact hps q h1
    | inr h2 =>
      cases h2 with
      | head _ => exact hy
      | tail _ h3 => exact nomatch h3)⟩

/-- **every query element of a loop state lies in the domain.** -/
theorem d0_state (y : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : y.2 = revL ps)
    (T : List Bool) (n L l hh M : Nat) (gs : List (List Bool)) (rest : List Bool) (g : Nat -> List (List Bool))
    (hMg : M <= gs.length) (hsel : forall m, m < M -> selS gs m = cList (fun x => x) (g m))
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (y' x : List Bool) (hy' : pow2 y'.length = T.length) (hx : List.Mem x (seedL tr M)) :
    D0 (enc (enc (enc (cV (vc (CT (.list (.list .bool))) y)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y')
      (enc x [])) := by
  have ⟨m, hm, e⟩ := mem_seedL M x hx
  rw [e]
  exact d0_of y ps hy T y' m n L l hh gs rest (g m) (Nat.lt_of_lt_of_le hm hMg) (hsel m hm)
    (qin_of m n L l (ctxG hh gs rest) y' T ps hps hy')

end Found.Pnp3170

#print axioms Found.Pnp3170.mem_seedL
#print axioms Found.Pnp3170.qin_of
#print axioms Found.Pnp3170.d0_state
