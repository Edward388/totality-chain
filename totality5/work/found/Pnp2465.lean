/-
  T330 piece 2465. found/Pnp2465 -- W37 tool (c): restrictions that kill the MOD_2 part (settled: new wall W39).
  Walls this tool was designed to avoid: W12 and W29 (it does not shrink formulas under restrictions; it tries to make
  every MOD_2 gate constant so that only MOD_3 gates remain and the prime-3 Smolensky chain applies).
  Result: the tool cannot work for all formulas. The chain layer d_j = x_j xor x_(j+1) (n MOD_2 gates of fan-in 2)
  can be put under any formula without changing its value, because x is recovered from x_0 and the d_j by prefix
  xors (unchain_diff, prepend). And any substitution rho of the inputs by functions of new variables y under which
  every chain gate is constant (affine or not) makes all inputs functions of the single bit rho y 0 (kill_chain), so
  every formula on x_0, ..., x_n becomes a function of one bit (one_bit). Killing the MOD_2 gates therefore kills the
  function: wall W39 (a restriction that makes all MOD_2 gates constant leaves one free bit).
    * xx, unchain, unchain_diff, prepend, kill_chain, VarsLe, VarsLeL, ev_congr_le, evL_congr_le, one_bit.
  CIC dependence: none.
-/
import lib.acc.AccCompose
namespace Found.Pnp2465
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA cntM wrapM)

theorem xx : forall a b : Bool, xor a (xor a b) = b
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

/-- Prefix xors: unchain a d i = a xor d 0 xor ... xor d (i - 1). -/
def unchain (a : Bool) (d : Nat -> Bool) : Nat -> Bool
  | 0 => a
  | i + 1 => xor (unchain a d i) (d i)

/-- **The chain layer loses nothing**: x is recovered from x 0 and the differences x j xor x (j + 1). -/
theorem unchain_diff (x : Nat -> Bool) : forall i : Nat, unchain (x 0) (fun j => xor (x j) (x (j + 1))) i = x i
  | 0 => rfl
  | i + 1 => by
    show xor (unchain (x 0) (fun j => xor (x j) (x (j + 1))) i) (xor (x i) (x (i + 1))) = x (i + 1)
    rw [unchain_diff x i, xx]

/-- **Prepending the chain layer**: every formula reads the same value through x 0 and the chain gates. -/
theorem prepend (x : Nat -> Bool) (G : AF) :
    evA x G = evA (unchain (x 0) (fun j => xor (x j) (x (j + 1)))) G :=
  LibAccCompose.ev_congr _ _ (fun i => (unchain_diff x i).symm) G

/-- **Killing the chain collapses the inputs**: if every chain gate is constant under the substitution rho, then
  all inputs x 0, ..., x n are determined by x 0. -/
theorem kill_chain (ρ : (Nat -> Bool) -> Nat -> Bool) (n : Nat)
    (h : forall j, j < n -> forall y y' : Nat -> Bool, xor (ρ y j) (ρ y (j + 1)) = xor (ρ y' j) (ρ y' (j + 1)))
    (y y' : Nat -> Bool) (h0 : ρ y 0 = ρ y' 0) : forall i, i <= n -> ρ y i = ρ y' i
  | 0, _ => h0
  | i + 1, hi => by
    have hl : i < n := hi
    have ih := kill_chain ρ n h y y' h0 i (Nat.le_of_lt hl)
    have hc := h i hl y y'
    have a : ρ y (i + 1) = xor (ρ y i) (xor (ρ y i) (ρ y (i + 1))) := (xx _ _).symm
    have b : ρ y' (i + 1) = xor (ρ y' i) (xor (ρ y' i) (ρ y' (i + 1))) := (xx _ _).symm
    rw [a, b, hc, ih]

mutual
/-- Every variable of the formula has index at most n. -/
def VarsLe (n : Nat) : AF -> Prop
  | .var i => i <= n
  | .neg f => VarsLe n f
  | .andG l => VarsLeL n l
  | .orG l => VarsLeL n l
  | .modG _ l => VarsLeL n l
def VarsLeL (n : Nat) : AFL -> Prop
  | .nil => True
  | .cons f l => VarsLe n f /\ VarsLeL n l
end

mutual
theorem ev_congr_le (n : Nat) (x y : Nat -> Bool) (h : forall i, i <= n -> x i = y i) :
    forall f : AF, VarsLe n f -> evA x f = evA y f
  | .var i, hv => h i hv
  | .neg f, hv => by show (!evA x f) = !evA y f; rw [ev_congr_le n x y h f hv]
  | .andG l, hv => (evL_congr_le n x y h l hv).1
  | .orG l, hv => (evL_congr_le n x y h l hv).2.1
  | .modG m l, hv => by
    show (match cntM x m l with | 0 => false | _ + 1 => true) = (match cntM y m l with | 0 => false | _ + 1 => true)
    rw [(evL_congr_le n x y h l hv).2.2 m]
theorem evL_congr_le (n : Nat) (x y : Nat -> Bool) (h : forall i, i <= n -> x i = y i) : forall l : AFL, VarsLeL n l ->
    allA x l = allA y l /\ anyA x l = anyA y l /\ forall m, cntM x m l = cntM y m l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l, hv => by
    have ih := evL_congr_le n x y h l hv.2
    have hf := ev_congr_le n x y h f hv.1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x f && allA x l) = (evA y f && allA y l); rw [hf, ih.1]
    · show (evA x f || anyA x l) = (evA y f || anyA y l); rw [hf, ih.2.1]
    · show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
        (match evA y f with | true => wrapM m (cntM y m l + 1) | false => cntM y m l)
      rw [hf, ih.2.2 m]
end

/-- **Wall W39**: under a substitution that makes every chain gate constant, every formula on x 0, ..., x n is a
  function of the single bit rho y 0. -/
theorem one_bit (ρ : (Nat -> Bool) -> Nat -> Bool) (n : Nat)
    (h : forall j, j < n -> forall y y' : Nat -> Bool, xor (ρ y j) (ρ y (j + 1)) = xor (ρ y' j) (ρ y' (j + 1)))
    (G : AF) (hG : VarsLe n G) (y y' : Nat -> Bool) (h0 : ρ y 0 = ρ y' 0) : evA (ρ y) G = evA (ρ y') G :=
  ev_congr_le n _ _ (kill_chain ρ n h y y' h0) G hG

end Found.Pnp2465

#print axioms Found.Pnp2465.xx
#print axioms Found.Pnp2465.unchain_diff
#print axioms Found.Pnp2465.prepend
#print axioms Found.Pnp2465.kill_chain
#print axioms Found.Pnp2465.ev_congr_le
#print axioms Found.Pnp2465.evL_congr_le
#print axioms Found.Pnp2465.one_bit
