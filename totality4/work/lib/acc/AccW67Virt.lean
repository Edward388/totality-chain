/-
  lib/acc/AccW67Virt.lean — T46 shared library, P vs NP cell 5' (round 1411, wall W67 route V2). **The mod-3 channel needs
  exponentially many parity characters for the second count bit (fk_exp).** On x ∈ {0,1}^(k+1) let g(x) = Σ_{(S,c) ∈ F} c·χ_S(x)
  over F_3 (χ_S = (−1)^|x ∧ S|) and let L be one parity. If b2(|x|) is a function of (χ_L(x), g(x)), then
  2^k <= 30 ((|F| + 1)^2 + 1) + 1, so |F| >= 2^(k/2)/6 - 2. Proof: on each of the six classes the indicator
  [χ_L = l][g = v] = (1 − (χ_L − l)^2)(1 − (g − v)^2) is a sum of at most 5 ((|F|+1)^2 + 1) characters (mulS, sg_xor), so
  b2 is a sum of the characters of a list D of that size times 6 (rep_B); a Walsh coefficient at T vanishes unless T is in D
  (orth_zero, sg_sum_zero), so at most |D| sets T carry a nonzero coefficient (cnt_D, uniq); but AccWalsh4.walsh_b2_win
  and the level count (win2) give at least 2^k − 1 such T (cnt_nT2, wT_eq). This is the special case of wall W67 where the
  mod-3 part of the top reads parities of input blocks (rounds 1405–1408). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLevelCnt
namespace LibAccW67Virt
set_option autoImplicit false
open LibAccWin5 (Z3 add mul nz)
open LibAccWin5.Z3
open LibAccWalsh5 (neg allX cntF cntT)
open LibAccWalsh4 (R4 sg w4 sumR term pos L2 Q addR wsum_eq walsh_b2_win)
open LibAccWalsh4.Z4
open LibAccLevelCnt (ind)

/-! ### F_3 algebra -/
theorem add_assoc' (a b c : Z3) : add (add a b) c = add a (add b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem add_z0 (a : Z3) : add a z0 = a := by cases a <;> rfl
theorem mul_add' (a b c : Z3) : mul a (add b c) = add (mul a b) (mul a c) := by cases a <;> cases b <;> cases c <;> rfl
theorem add_mul' (a b c : Z3) : mul (add a b) c = add (mul a c) (mul b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem mul_assoc' (a b c : Z3) : mul (mul a b) c = mul a (mul b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem mul_comm' (a b : Z3) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem mul_z1 (a : Z3) : mul a z1 = a := by cases a <;> rfl
theorem mul_z0 (a : Z3) : mul a z0 = z0 := by cases a <;> rfl

def sumX (f : List Bool → Z3) : List (List Bool) → Z3
  | [] => z0
  | x :: A => add (f x) (sumX f A)

theorem sumX_app (f : List Bool → Z3) : ∀ A B : List (List Bool), sumX f (A ++ B) = add (sumX f A) (sumX f B)
  | [], _ => rfl
  | x :: A, B => by
    show add (f x) (sumX f (A ++ B)) = add (add (f x) (sumX f A)) (sumX f B)
    rw [sumX_app f A B, add_assoc']

theorem sumX_map (f : List Bool → Z3) (g : List Bool → List Bool) : ∀ A : List (List Bool),
    sumX f (A.map g) = sumX (fun x => f (g x)) A
  | [] => rfl
  | x :: A => by
    show add (f (g x)) (sumX f (A.map g)) = add (f (g x)) (sumX (fun x => f (g x)) A)
    rw [sumX_map f g A]

theorem sumX_congr (f g : List Bool → Z3) (h : ∀ x, f x = g x) : ∀ A : List (List Bool), sumX f A = sumX g A
  | [] => rfl
  | x :: A => by
    show add (f x) (sumX f A) = add (g x) (sumX g A)
    rw [h x, sumX_congr f g h A]

theorem sumX_add (f g : List Bool → Z3) : ∀ A : List (List Bool),
    sumX (fun x => add (f x) (g x)) A = add (sumX f A) (sumX g A)
  | [] => rfl
  | x :: A => by
    show add (add (f x) (g x)) (sumX (fun x => add (f x) (g x)) A) = add (add (f x) (sumX f A)) (add (g x) (sumX g A))
    rw [sumX_add f g A]
    generalize f x = a
    generalize g x = b
    generalize sumX f A = c
    generalize sumX g A = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sumX_smul (c : Z3) (f : List Bool → Z3) : ∀ A : List (List Bool),
    sumX (fun x => mul c (f x)) A = mul c (sumX f A)
  | [] => by cases c <;> rfl
  | x :: A => by
    show add (mul c (f x)) (sumX (fun x => mul c (f x)) A) = mul c (add (f x) (sumX f A))
    rw [sumX_smul c f A, mul_add']

theorem allX_len : ∀ ts us : List Bool, ts.length = us.length → allX ts = allX us
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | _ :: ts, _ :: us, h => by
    show (allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x) =
      (allX us).map (fun x => false :: x) ++ (allX us).map (fun x => true :: x)
    rw [allX_len ts us (Nat.succ.inj h)]

theorem sumX_congrA (f g : List Bool → Z3) : ∀ ts : List Bool, (∀ x : List Bool, x.length = ts.length → f x = g x) →
    sumX f (allX ts) = sumX g (allX ts)
  | [], h => by
    show add (f []) z0 = add (g []) z0
    rw [h [] rfl]
  | t :: ts, h => by
    show sumX f ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) =
      sumX g ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x))
    rw [sumX_app, sumX_app, sumX_map, sumX_map, sumX_map, sumX_map,
      sumX_congrA (fun x => f (false :: x)) (fun x => g (false :: x)) ts (fun x hx => h (false :: x) (congrArg Nat.succ hx)),
      sumX_congrA (fun x => f (true :: x)) (fun x => g (true :: x)) ts (fun x hx => h (true :: x) (congrArg Nat.succ hx))]

/-! ### characters -/
def xorL : List Bool → List Bool → List Bool
  | [], V => V
  | u :: U, [] => u :: U
  | u :: U, v :: V => xor u v :: xorL U V

theorem sg_xor : ∀ (U V x : List Bool), mul (sg U x) (sg V x) = sg (xorL U V) x
  | [], V, x => rfl
  | u :: U, [], x => mul_z1 _
  | _ :: _, _ :: _, [] => rfl
  | u :: U, v :: V, b :: x => by
    show mul (cond (u && b) (neg (sg U x)) (sg U x)) (cond (v && b) (neg (sg V x)) (sg V x)) =
      cond (xor u v && b) (neg (sg (xorL U V) x)) (sg (xorL U V) x)
    rw [← sg_xor U V x]
    generalize sg U x = p
    generalize sg V x = q
    cases u <;> cases v <;> cases b <;> cases p <;> cases q <;> rfl

theorem sg_ne : ∀ (U x : List Bool), sg U x = z1 ∨ sg U x = z2
  | [], _ => .inl rfl
  | _ :: _, [] => .inl rfl
  | u :: U, b :: x => by
    show cond (u && b) (neg (sg U x)) (sg U x) = z1 ∨ cond (u && b) (neg (sg U x)) (sg U x) = z2
    cases sg_ne U x with
    | inl h => rw [h]; cases (u && b) <;> decide
    | inr h => rw [h]; cases (u && b) <;> decide

/-- U has a true among its first |ts| entries. -/
def hasT : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | _ :: ts, u :: U => u || hasT ts U

theorem sumX_neg (f : List Bool → Z3) (A : List (List Bool)) : sumX (fun x => neg (f x)) A = neg (sumX f A) := by
  have e : ∀ y : Z3, neg y = mul z2 y := by intro y; cases y <;> rfl
  rw [sumX_congr (fun x => neg (f x)) (fun x => mul z2 (f x)) (fun x => e (f x)), sumX_smul, e]

theorem sg_sum_zero : ∀ (ts U : List Bool), hasT ts U = true → sumX (sg U) (allX ts) = z0
  | [], _, h => Bool.noConfusion (show false = true from h)
  | _ :: _, [], h => Bool.noConfusion (show false = true from h)
  | t :: ts, u :: U, h => by
    show sumX (sg (u :: U)) ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) = z0
    rw [sumX_app, sumX_map, sumX_map]
    have e0 : sumX (fun x => sg (u :: U) (false :: x)) (allX ts) = sumX (sg U) (allX ts) :=
      sumX_congr _ _ (fun x => by show cond (u && false) (neg (sg U x)) (sg U x) = sg U x; cases u <;> rfl) _
    rw [e0]
    cases u with
    | true =>
      have e1 : sumX (fun x => sg (true :: U) (true :: x)) (allX ts) = neg (sumX (sg U) (allX ts)) :=
        (sumX_congr _ (fun x => neg (sg U x)) (fun x => rfl) _).trans (sumX_neg _ _)
      rw [e1]
      generalize sumX (sg U) (allX ts) = s
      cases s <;> rfl
    | false =>
      have e1 : sumX (fun x => sg (false :: U) (true :: x)) (allX ts) = sumX (sg U) (allX ts) :=
        sumX_congr _ _ (fun x => rfl) _
      rw [e1, sg_sum_zero ts U h]
      rfl

/-! ### spectra -/
def evS : List (List Bool × Z3) → List Bool → Z3
  | [], _ => z0
  | p :: P, x => add (mul p.2 (sg p.1 x)) (evS P x)

def scl (c : Z3) : List (List Bool × Z3) → List (List Bool × Z3)
  | [] => []
  | p :: P => (p.1, mul c p.2) :: scl c P

def tms (p : List Bool × Z3) : List (List Bool × Z3) → List (List Bool × Z3)
  | [] => []
  | q :: Q => (xorL p.1 q.1, mul p.2 q.2) :: tms p Q

def mulS : List (List Bool × Z3) → List (List Bool × Z3) → List (List Bool × Z3)
  | [], _ => []
  | p :: P, Q => tms p Q ++ mulS P Q

def lenL {α : Type} : List α → Nat
  | [] => 0
  | _ :: A => lenL A + 1

theorem lenL_app {α : Type} : ∀ A B : List α, lenL (A ++ B) = lenL A + lenL B
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show lenL (A ++ B) + 1 = lenL A + 1 + lenL B
    rw [lenL_app A B, Nat.add_right_comm]

theorem len_scl (c : Z3) : ∀ P, lenL (scl c P) = lenL P
  | [] => rfl
  | _ :: P => congrArg (· + 1) (len_scl c P)

theorem len_tms (p : List Bool × Z3) : ∀ Q, lenL (tms p Q) = lenL Q
  | [] => rfl
  | _ :: Q => congrArg (· + 1) (len_tms p Q)

theorem len_mulS (Q : List (List Bool × Z3)) : ∀ P, lenL (mulS P Q) = lenL P * lenL Q
  | [] => (Nat.zero_mul _).symm
  | p :: P => by
    show lenL (tms p Q ++ mulS P Q) = (lenL P + 1) * lenL Q
    rw [lenL_app, len_tms, len_mulS Q P, Nat.succ_mul, Nat.add_comm]

theorem evS_app (x : List Bool) : ∀ P Q, evS (P ++ Q) x = add (evS P x) (evS Q x)
  | [], _ => rfl
  | p :: P, Q => by
    show add (mul p.2 (sg p.1 x)) (evS (P ++ Q) x) = add (add (mul p.2 (sg p.1 x)) (evS P x)) (evS Q x)
    rw [evS_app x P Q, add_assoc']

theorem evS_scl (c : Z3) (x : List Bool) : ∀ P, evS (scl c P) x = mul c (evS P x)
  | [] => by cases c <;> rfl
  | p :: P => by
    show add (mul (mul c p.2) (sg p.1 x)) (evS (scl c P) x) = mul c (add (mul p.2 (sg p.1 x)) (evS P x))
    rw [evS_scl c x P, mul_add', mul_assoc']

theorem evS_tms (p : List Bool × Z3) (x : List Bool) : ∀ Q, evS (tms p Q) x = mul (mul p.2 (sg p.1 x)) (evS Q x)
  | [] => by
    show z0 = mul (mul p.2 (sg p.1 x)) z0
    rw [mul_z0]
  | q :: Q => by
    show add (mul (mul p.2 q.2) (sg (xorL p.1 q.1) x)) (evS (tms p Q) x) =
      mul (mul p.2 (sg p.1 x)) (add (mul q.2 (sg q.1 x)) (evS Q x))
    rw [evS_tms p x Q, ← sg_xor, mul_add']
    generalize p.2 = a
    generalize q.2 = b
    generalize sg p.1 x = c
    generalize sg q.1 x = d
    generalize evS Q x = e
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem evS_mulS (Q : List (List Bool × Z3)) (x : List Bool) : ∀ P, evS (mulS P Q) x = mul (evS P x) (evS Q x)
  | [] => rfl
  | p :: P => by
    show evS (tms p Q ++ mulS P Q) x = mul (add (mul p.2 (sg p.1 x)) (evS P x)) (evS Q x)
    rw [evS_app, evS_tms, evS_mulS Q x P, add_mul']

/-! ### indicators -/
def eqZ (a b : Z3) : Z3 := cond (decide (a = b)) z1 z0

theorem eqZ_poly (a b : Z3) : eqZ a b = add z1 (mul z2 (mul (add a (neg b)) (add a (neg b)))) := by
  cases a <;> cases b <;> rfl

/-- spectrum of [f = v] from a spectrum P of f. -/
def eqS (P : List (List Bool × Z3)) (v : Z3) : List (List Bool × Z3) :=
  ([], z1) :: scl z2 (mulS (P ++ [([], neg v)]) (P ++ [([], neg v)]))

theorem evS_eqS (P : List (List Bool × Z3)) (v : Z3) (x : List Bool) : evS (eqS P v) x = eqZ (evS P x) v := by
  show add (mul z1 (sg [] x)) (evS (scl z2 (mulS (P ++ [([], neg v)]) (P ++ [([], neg v)]))) x) = eqZ (evS P x) v
  rw [evS_scl, evS_mulS, evS_app, eqZ_poly]
  show add z1 (mul z2 (mul (add (evS P x) (add (mul (neg v) z1) z0)) (add (evS P x) (add (mul (neg v) z1) z0)))) = _
  rw [mul_z1, add_z0]

theorem len_eqS (P : List (List Bool × Z3)) (v : Z3) : lenL (eqS P v) = (lenL P + 1) * (lenL P + 1) + 1 := by
  show lenL (scl z2 (mulS (P ++ [([], neg v)]) (P ++ [([], neg v)]))) + 1 = _
  rw [len_scl, len_mulS, lenL_app]
  rfl

/-! ### the six-class representation of b2 -/
def b2v : LibAccWalsh4.Z4 → Z3
  | r0 => z0
  | r1 => z0
  | r2 => z1
  | r3 => z1

def B (x : List Bool) : Z3 := b2v (w4 x)

def isOne : Z3 → Bool
  | z0 => false
  | z1 => true
  | z2 => false

def anyL (p : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | x :: A => p x || anyL p A

theorem anyL_app (p : List Bool → Bool) : ∀ A B, anyL p (A ++ B) = (anyL p A || anyL p B)
  | [], _ => rfl
  | x :: A, B => by
    show (p x || anyL p (A ++ B)) = ((p x || anyL p A) || anyL p B)
    rw [anyL_app p A B, Bool.or_assoc]

theorem anyL_map (p : List Bool → Bool) (g : List Bool → List Bool) : ∀ A, anyL p (A.map g) = anyL (fun x => p (g x)) A
  | [] => rfl
  | x :: A => by
    show (p (g x) || anyL p (A.map g)) = (p (g x) || anyL (fun x => p (g x)) A)
    rw [anyL_map p g A]

theorem anyL_intro (p : List Bool → Bool) : ∀ (ts x : List Bool), x.length = ts.length → p x = true → anyL p (allX ts) = true
  | [], [], _, h => by show (p [] || false) = true; rw [h]; rfl
  | [], _ :: _, hl, _ => absurd hl (fun e => Nat.noConfusion e)
  | _ :: _, [], hl, _ => absurd hl (fun e => Nat.noConfusion e)
  | _ :: ts, b :: x, hl, h => by
    show anyL p ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) = true
    rw [anyL_app, anyL_map, anyL_map]
    cases b with
    | false => rw [anyL_intro (fun x => p (false :: x)) ts x (Nat.succ.inj hl) h]; rfl
    | true => rw [anyL_intro (fun x => p (true :: x)) ts x (Nat.succ.inj hl) h, Bool.or_true]

theorem anyL_elim (p : List Bool → Bool) : ∀ ts : List Bool, anyL p (allX ts) = true → ∃ y : List Bool, y.length = ts.length ∧ p y = true
  | [], h => by
    have h' : (p [] || false) = true := h
    rw [Bool.or_false] at h'
    exact ⟨[], rfl, h'⟩
  | _ :: ts, h => by
    have h' : anyL p ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) = true := h
    rw [anyL_app, anyL_map, anyL_map] at h'
    cases h0 : anyL (fun x => p (false :: x)) (allX ts) with
    | true =>
      obtain ⟨y, hy, hp⟩ := anyL_elim (fun x => p (false :: x)) ts h0
      exact ⟨false :: y, congrArg Nat.succ hy, hp⟩
    | false =>
      rw [h0, Bool.false_or] at h'
      obtain ⟨y, hy, hp⟩ := anyL_elim (fun x => p (true :: x)) ts h'
      exact ⟨true :: y, congrArg Nat.succ hy, hp⟩

/-- the six-term selector. -/
def sel (P : Z3 → Z3 → Z3) (l0 v0 : Z3) : Z3 :=
  add (mul (mul (eqZ l0 z1) (eqZ v0 z0)) (P z1 z0)) (add (mul (mul (eqZ l0 z1) (eqZ v0 z1)) (P z1 z1))
  (add (mul (mul (eqZ l0 z1) (eqZ v0 z2)) (P z1 z2)) (add (mul (mul (eqZ l0 z2) (eqZ v0 z0)) (P z2 z0))
  (add (mul (mul (eqZ l0 z2) (eqZ v0 z1)) (P z2 z1)) (mul (mul (eqZ l0 z2) (eqZ v0 z2)) (P z2 z2))))))

theorem sel_eq (P : Z3 → Z3 → Z3) (l0 v0 : Z3) (hl : l0 = z1 ∨ l0 = z2) : sel P l0 v0 = P l0 v0 := by
  cases hl with
  | inl h => rw [h]; cases v0 <;> first | rfl | exact add_z0 _
  | inr h => rw [h]; cases v0 <;> first | rfl | exact add_z0 _

section rep
variable (ts L : List Bool) (F : List (List Bool × Z3))

def cls (y : List Bool) (l v : Z3) : Bool := decide (sg L y = l) && decide (evS F y = v)

def phi (l v : Z3) : Z3 := cond (anyL (fun y => cls L F y l v && isOne (B y)) (allX ts)) z1 z0

def LS : List (List Bool × Z3) := [(L, z1)]

theorem evS_LS (x : List Bool) : evS (LS L) x = sg L x := add_z0 _

/-- the spectrum of the class (l, v), scaled by phi. -/
def Dc (l v : Z3) : List (List Bool × Z3) := scl (phi ts L F l v) (mulS (eqS (LS L) l) (eqS F v))

def Dall : List (List Bool × Z3) :=
  Dc ts L F z1 z0 ++ Dc ts L F z1 z1 ++ Dc ts L F z1 z2 ++ Dc ts L F z2 z0 ++ Dc ts L F z2 z1 ++ Dc ts L F z2 z2

theorem evS_Dc (l v : Z3) (x : List Bool) :
    evS (Dc ts L F l v) x = mul (mul (eqZ (sg L x) l) (eqZ (evS F x) v)) (phi ts L F l v) := by
  show evS (scl (phi ts L F l v) (mulS (eqS (LS L) l) (eqS F v))) x = _
  rw [evS_scl, evS_mulS, evS_eqS, evS_eqS, evS_LS, mul_comm']

theorem add5 (a b c d e f : Z3) :
    add (add (add (add (add a b) c) d) e) f = add a (add b (add c (add d (add e f)))) := by
  rw [add_assoc', add_assoc', add_assoc', add_assoc']

theorem evS_Dall (x : List Bool) : evS (Dall ts L F) x = sel (phi ts L F) (sg L x) (evS F x) := by
  show evS (Dc ts L F z1 z0 ++ Dc ts L F z1 z1 ++ Dc ts L F z1 z2 ++ Dc ts L F z2 z0 ++ Dc ts L F z2 z1 ++ Dc ts L F z2 z2) x = _
  rw [evS_app, evS_app, evS_app, evS_app, evS_app, evS_Dc, evS_Dc, evS_Dc, evS_Dc, evS_Dc, evS_Dc]
  exact add5 _ _ _ _ _ _

theorem six (M : Nat) : M + M + M + M + M + M = 6 * M := by
  rw [Nat.succ_mul 5 M, Nat.succ_mul 4 M, Nat.succ_mul 3 M, Nat.succ_mul 2 M, Nat.succ_mul 1 M, Nat.one_mul]

theorem len_Dall : lenL (Dall ts L F) = 6 * (5 * ((lenL F + 1) * (lenL F + 1) + 1)) := by
  have h : ∀ l v, lenL (Dc ts L F l v) = 5 * ((lenL F + 1) * (lenL F + 1) + 1) := by
    intro l v
    show lenL (scl (phi ts L F l v) (mulS (eqS (LS L) l) (eqS F v))) = _
    rw [len_scl, len_mulS, len_eqS, len_eqS]
    rfl
  show lenL (Dc ts L F z1 z0 ++ Dc ts L F z1 z1 ++ Dc ts L F z1 z2 ++ Dc ts L F z2 z0 ++ Dc ts L F z2 z1 ++ Dc ts L F z2 z2) = _
  rw [lenL_app, lenL_app, lenL_app, lenL_app, lenL_app, h, h, h, h, h, h]
  generalize 5 * ((lenL F + 1) * (lenL F + 1) + 1) = M
  exact six M

theorem B_vals (x : List Bool) : B x = z0 ∨ B x = z1 := by
  show b2v (w4 x) = z0 ∨ b2v (w4 x) = z1
  cases w4 x
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl

/-- **rep_B**: if b2 is a function of (chi_L, g) on length-|ts| inputs, it equals the spectrum Dall there. -/
theorem rep_B (H : ∀ x y : List Bool, x.length = ts.length → y.length = ts.length → sg L x = sg L y →
      evS F x = evS F y → B x = B y)
    (x : List Bool) (hx : x.length = ts.length) : B x = evS (Dall ts L F) x := by
  rw [evS_Dall, sel_eq _ _ _ (sg_ne L x)]
  show B x = cond (anyL (fun y => cls L F y (sg L x) (evS F x) && isOne (B y)) (allX ts)) z1 z0
  cases B_vals x with
  | inr h1 =>
    have hx1 : (cls L F x (sg L x) (evS F x) && isOne (B x)) = true := by
      rw [h1]
      show (decide (sg L x = sg L x) && decide (evS F x = evS F x) && true) = true
      rw [decide_eq_true rfl, decide_eq_true rfl]
      rfl
    rw [anyL_intro _ ts x hx hx1, h1]
    rfl
  | inl h0 =>
    cases ha : anyL (fun y => cls L F y (sg L x) (evS F x) && isOne (B y)) (allX ts) with
    | false => exact h0
    | true =>
      obtain ⟨y, hy, hp⟩ := anyL_elim _ ts ha
      have hp' : (decide (sg L y = sg L x) && decide (evS F y = evS F x) && isOne (B y)) = true := hp
      cases hd1 : decide (sg L y = sg L x) with
      | false => rw [hd1] at hp'; exact Bool.noConfusion (show false = true from hp')
      | true =>
        cases hd2 : decide (evS F y = evS F x) with
        | false => rw [hd1, hd2] at hp'; exact Bool.noConfusion (show false = true from hp')
        | true =>
          rw [hd1, hd2] at hp'
          have hb := H x y hx hy (of_decide_eq_true hd1).symm (of_decide_eq_true hd2).symm
          rw [← hb, h0] at hp'
          exact Bool.noConfusion (show false = true from hp')

end rep

/-! ### vanishing of Walsh coefficients off the spectrum -/
def allH (ts T : List Bool) : List (List Bool × Z3) → Bool
  | [] => true
  | p :: P => hasT ts (xorL p.1 T) && allH ts T P

theorem orth_zero (ts T : List Bool) : ∀ P : List (List Bool × Z3), allH ts T P = true →
    sumX (fun x => mul (evS P x) (sg T x)) (allX ts) = z0
  | [], _ => by
    show sumX (fun x => mul z0 (sg T x)) (allX ts) = z0
    have e := sumX_smul z0 (sg T) (allX ts)
    exact e
  | p :: P, h => by
    have h' : (hasT ts (xorL p.1 T) && allH ts T P) = true := h
    have h1 : hasT ts (xorL p.1 T) = true := by
      cases hh : hasT ts (xorL p.1 T) with
      | true => rfl
      | false => rw [hh] at h'; exact Bool.noConfusion (show false = true from h')
    have h2 : allH ts T P = true := by
      cases hh : allH ts T P with
      | true => rfl
      | false => rw [hh, Bool.and_false] at h'; exact Bool.noConfusion (show false = true from h')
    show sumX (fun x => mul (add (mul p.2 (sg p.1 x)) (evS P x)) (sg T x)) (allX ts) = z0
    rw [sumX_congr _ (fun x => add (mul p.2 (sg (xorL p.1 T) x)) (mul (evS P x) (sg T x)))
      (fun x => by rw [add_mul', mul_assoc', sg_xor]), sumX_add, sumX_smul, sg_sum_zero ts _ h1, orth_zero ts T P h2,
      mul_z0]
    rfl

/-! ### counting -/
def cntL (p : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | x :: A => ind (p x) + cntL p A

theorem cntL_app (p : List Bool → Bool) : ∀ A B, cntL p (A ++ B) = cntL p A + cntL p B
  | [], B => (Nat.zero_add _).symm
  | x :: A, B => by
    show ind (p x) + cntL p (A ++ B) = ind (p x) + cntL p A + cntL p B
    rw [cntL_app p A B, Nat.add_assoc]

theorem cntL_map (p : List Bool → Bool) (g : List Bool → List Bool) : ∀ A, cntL p (A.map g) = cntL (fun x => p (g x)) A
  | [] => rfl
  | x :: A => by
    show ind (p (g x)) + cntL p (A.map g) = ind (p (g x)) + cntL (fun x => p (g x)) A
    rw [cntL_map p g A]

theorem cntL_false : ∀ A : List (List Bool), cntL (fun _ => false) A = 0
  | [] => rfl
  | _ :: A => by show 0 + cntL (fun _ => false) A = 0; rw [cntL_false A]

theorem cntL_or (p q : List Bool → Bool) : ∀ A, cntL (fun x => p x || q x) A ≤ cntL p A + cntL q A
  | [] => Nat.le_refl 0
  | x :: A => by
    show ind (p x || q x) + cntL (fun x => p x || q x) A ≤ ind (p x) + cntL p A + (ind (q x) + cntL q A)
    have h := cntL_or p q A
    have hx : ind (p x || q x) ≤ ind (p x) + ind (q x) := by
      cases p x <;> cases q x <;> decide
    refine Nat.le_trans (Nat.add_le_add hx h) (Nat.le_of_eq ?_)
    generalize ind (p x) = a
    generalize ind (q x) = b
    generalize cntL p A = c
    generalize cntL q A = d
    lib_nat

theorem cntL_monoA (p q : List Bool → Bool) : ∀ ts : List Bool, (∀ x : List Bool, x.length = ts.length → p x = true → q x = true) →
    cntL p (allX ts) ≤ cntL q (allX ts)
  | [], h => by
    show ind (p []) + 0 ≤ ind (q []) + 0
    cases hp : p [] with
    | false => exact Nat.zero_le _
    | true => rw [h [] rfl hp]; exact Nat.le_refl _
  | t :: ts, h => by
    show cntL p ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) ≤
      cntL q ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x))
    rw [cntL_app, cntL_app, cntL_map, cntL_map, cntL_map, cntL_map]
    exact Nat.add_le_add
      (cntL_monoA (fun x => p (false :: x)) (fun x => q (false :: x)) ts (fun x hx => h (false :: x) (congrArg Nat.succ hx)))
      (cntL_monoA (fun x => p (true :: x)) (fun x => q (true :: x)) ts (fun x hx => h (true :: x) (congrArg Nat.succ hx)))

/-- at most one T of length |ts| agrees with U on the first |ts| places. -/
theorem uniq : ∀ (ts U : List Bool), cntL (fun T => !hasT ts (xorL U T)) (allX ts) ≤ 1
  | [], _ => Nat.le_refl _
  | t :: ts, [] => by
    show cntL (fun T => !hasT (t :: ts) (xorL [] T)) ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) ≤ 1
    rw [cntL_app, cntL_map, cntL_map]
    show cntL (fun T => !hasT ts (xorL [] T)) (allX ts) + cntL (fun _ => false) (allX ts) ≤ 1
    rw [cntL_false, Nat.add_zero]
    exact uniq ts []
  | t :: ts, u :: U => by
    show cntL (fun T => !hasT (t :: ts) (xorL (u :: U) T)) ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) ≤ 1
    rw [cntL_app, cntL_map, cntL_map]
    cases u with
    | false =>
      show cntL (fun T => !hasT ts (xorL U T)) (allX ts) + cntL (fun _ => false) (allX ts) ≤ 1
      rw [cntL_false, Nat.add_zero]
      exact uniq ts U
    | true =>
      show cntL (fun _ => false) (allX ts) + cntL (fun T => !hasT ts (xorL U T)) (allX ts) ≤ 1
      rw [cntL_false, Nat.zero_add]
      exact uniq ts U

theorem cntL_congr (p q : List Bool → Bool) (h : ∀ x, p x = q x) : ∀ A, cntL p A = cntL q A
  | [] => rfl
  | x :: A => by
    show ind (p x) + cntL p A = ind (q x) + cntL q A
    rw [h x, cntL_congr p q h A]

theorem cnt_D (ts T0 : List Bool) : ∀ P : List (List Bool × Z3), cntL (fun T => !allH ts T P) (allX ts) ≤ lenL P
  | [] => by
    show cntL (fun _ => false) (allX ts) ≤ 0
    rw [cntL_false]; exact Nat.le_refl 0
  | p :: P => by
    have e : ∀ T, (!allH ts T (p :: P)) = (!hasT ts (xorL p.1 T) || !allH ts T P) := by
      intro T
      show (!(hasT ts (xorL p.1 T) && allH ts T P)) = _
      cases hasT ts (xorL p.1 T) <;> cases allH ts T P <;> rfl
    have h1 : cntL (fun T => !allH ts T (p :: P)) (allX ts) ≤
        cntL (fun T => !hasT ts (xorL p.1 T)) (allX ts) + cntL (fun T => !allH ts T P) (allX ts) := by
      have q := cntL_or (fun T => !hasT ts (xorL p.1 T)) (fun T => !allH ts T P) (allX ts)
      rw [cntL_congr _ _ e]
      exact q
    exact Nat.le_trans h1 (by
      rw [Nat.add_comm]
      exact Nat.add_le_add (cnt_D ts T0 P) (uniq ts p.1))


/-! ### the Walsh coefficient of b2 and the level count -/
def wT (ts T : List Bool) : Z3 := sumX (fun x => mul (B x) (sg T x)) (allX ts)

theorem L2_addR (u v : R4) : L2 (addR u v) = add (L2 u) (L2 v) := by
  show add (add u.a2 v.a2) (add u.a3 v.a3) = add (add u.a2 u.a3) (add v.a2 v.a3)
  generalize u.a2 = a
  generalize u.a3 = b
  generalize v.a2 = c
  generalize v.a3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem L2_sumR (f : List Bool → R4) : ∀ A : List (List Bool), L2 (sumR (A.map f)) = sumX (fun x => L2 (f x)) A
  | [] => rfl
  | x :: A => by
    show L2 (addR (f x) (sumR (A.map f))) = add (L2 (f x)) (sumX (fun x => L2 (f x)) A)
    rw [L2_addR, L2_sumR f A]

theorem L2_term (T x : List Bool) : L2 (term T x) = mul (B x) (sg T x) := by
  show L2 (pos (w4 x) (sg T x)) = mul (b2v (w4 x)) (sg T x)
  generalize w4 x = r
  generalize sg T x = c
  cases r <;> cases c <;> rfl

theorem wT_eq (ts T : List Bool) (hT : T.length = ts.length) : wT ts T = L2 (Q (cntF T) (cntT T)) := by
  show sumX (fun x => mul (B x) (sg T x)) (allX ts) = _
  rw [allX_len ts T hT.symm, ← wsum_eq T, L2_sumR]
  exact sumX_congr _ _ (fun x => (L2_term T x).symm) _

def nT2 : Nat → (Nat → Nat → Bool) → Nat
  | 0, c => ind (c 0 0)
  | k + 1, c => nT2 k (fun a b => c (a + 1) b) + nT2 k (fun a b => c a (b + 1))

theorem cnt_nT2 : ∀ (ts : List Bool) (c : Nat → Nat → Bool), cntL (fun T => c (cntF T) (cntT T)) (allX ts) = nT2 ts.length c
  | [], c => Nat.add_zero _
  | t :: ts, c => by
    show cntL (fun T => c (cntF T) (cntT T)) ((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)) = _
    rw [cntL_app, cntL_map, cntL_map]
    have h1 : cntL (fun T => c (cntF T + 1) (cntT T)) (allX ts) = nT2 ts.length (fun a b => c (a + 1) b) :=
      cnt_nT2 ts (fun a b => c (a + 1) b)
    have h2 : cntL (fun T => c (cntF T) (cntT T + 1)) (allX ts) = nT2 ts.length (fun a b => c a (b + 1)) :=
      cnt_nT2 ts (fun a b => c a (b + 1))
    show cntL (fun T => c (cntF T + 1) (cntT T)) (allX ts) + cntL (fun T => c (cntF T) (cntT T + 1)) (allX ts) =
      nT2 ts.length (fun a b => c (a + 1) b) + nT2 ts.length (fun a b => c a (b + 1))
    rw [h1, h2]

theorem nT2_mono : ∀ (k : Nat) (f g : Nat → Nat → Bool), (∀ a b, f a b = true → g a b = true) → nT2 k f ≤ nT2 k g
  | 0, f, g, h => by
    show ind (f 0 0) ≤ ind (g 0 0)
    cases hf : f 0 0 with
    | false => exact Nat.zero_le _
    | true => rw [h 0 0 hf]; exact Nat.le_refl 1
  | k + 1, f, g, h =>
    Nat.add_le_add (nT2_mono k _ _ (fun a b hab => h (a + 1) b hab)) (nT2_mono k _ _ (fun a b hab => h a (b + 1) hab))

theorem nT2_or : ∀ (k : Nat) (f g : Nat → Nat → Bool), nT2 k (fun a b => f a b || g a b) ≤ nT2 k f + nT2 k g
  | 0, f, g => by
    show ind (f 0 0 || g 0 0) ≤ ind (f 0 0) + ind (g 0 0)
    cases f 0 0 <;> cases g 0 0 <;> decide
  | k + 1, f, g => by
    show nT2 k (fun a b => f (a + 1) b || g (a + 1) b) + nT2 k (fun a b => f a (b + 1) || g a (b + 1)) ≤
      nT2 k (fun a b => f (a + 1) b) + nT2 k (fun a b => f a (b + 1)) +
        (nT2 k (fun a b => g (a + 1) b) + nT2 k (fun a b => g a (b + 1)))
    have h1 := nT2_or k (fun a b => f (a + 1) b) (fun a b => g (a + 1) b)
    have h2 := nT2_or k (fun a b => f a (b + 1)) (fun a b => g a (b + 1))
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    generalize nT2 k (fun a b => f (a + 1) b) = A
    generalize nT2 k (fun a b => g (a + 1) b) = B'
    generalize nT2 k (fun a b => f a (b + 1)) = C
    generalize nT2 k (fun a b => g a (b + 1)) = D
    lib_nat

theorem nT2_true : ∀ k, nT2 k (fun _ _ => true) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show nT2 k (fun _ _ => true) + nT2 k (fun _ _ => true) = 2 ^ k * 2
    rw [nT2_true k]
    generalize 2 ^ k = P
    lib_nat

theorem nT2_pos : ∀ k, nT2 k (fun _ b => !Nat.beq b 0) + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show nT2 k (fun _ b => !Nat.beq b 0) + nT2 k (fun _ b => !Nat.beq (b + 1) 0) + 1 = 2 ^ k * 2
    have e : nT2 k (fun _ b => !Nat.beq (b + 1) 0) = 2 ^ k := nT2_true k
    rw [e, Nat.add_right_comm, nT2_pos k]
    generalize 2 ^ k = P
    lib_nat

theorem win2 (c : Nat → Nat → Bool) (hw : ∀ a b, (c (a + 1) (b + 1) || c a (b + 2)) = true) (k : Nat) :
    2 ^ k ≤ nT2 (k + 1) c + 1 := by
  rw [← nT2_pos k]
  apply Nat.add_le_add_right
  show nT2 k (fun _ b => !Nat.beq b 0) ≤ nT2 k (fun a b => c (a + 1) b) + nT2 k (fun a b => c a (b + 1))
  refine Nat.le_trans (nT2_mono k _ (fun a b => c (a + 1) b || c a (b + 1)) ?_) (nT2_or k _ _)
  intro a b h
  match b with
  | 0 => exact Bool.noConfusion (show false = true from h)
  | b' + 1 => exact hw a b'

def c2 (a b : Nat) : Bool := nz (L2 (Q a b))

/-- **fk_exp**: if the second count bit on k + 1 inputs is a function of one parity chi_L and of
  g = Σ_{(S,c) ∈ F} c chi_S (over F_3), then 2^k <= 6 (5 ((|F| + 1)^2 + 1)) + 1. -/
theorem fk_exp (k : Nat) (ts L : List Bool) (F : List (List Bool × Z3)) (hts : ts.length = k + 1)
    (H : ∀ x y : List Bool, x.length = ts.length → y.length = ts.length → sg L x = sg L y →
      evS F x = evS F y → B x = B y) :
    2 ^ k ≤ 6 * (5 * ((lenL F + 1) * (lenL F + 1) + 1)) + 1 := by
  have h1 := win2 c2 (fun a b => walsh_b2_win a b) k
  have h2 : nT2 (k + 1) c2 = cntL (fun T => c2 (cntF T) (cntT T)) (allX ts) := by
    rw [← hts]; exact (cnt_nT2 ts c2).symm
  have h3 : cntL (fun T => c2 (cntF T) (cntT T)) (allX ts) ≤ cntL (fun T => !allH ts T (Dall ts L F)) (allX ts) :=
    cntL_monoA _ _ ts (fun T hT hc => by
      cases ha : allH ts T (Dall ts L F) with
      | false => rfl
      | true =>
        have ez : wT ts T = z0 :=
          (sumX_congrA (fun x => mul (B x) (sg T x)) (fun x => mul (evS (Dall ts L F) x) (sg T x)) ts
            (fun x hx => by rw [rep_B ts L F H x hx])).trans (orth_zero ts T _ ha)
        have hc' : nz (L2 (Q (cntF T) (cntT T))) = true := hc
        rw [← wT_eq ts T hT, ez] at hc'
        exact Bool.noConfusion (show false = true from hc'))
  have h4 := cnt_D ts ts (Dall ts L F)
  rw [len_Dall] at h4
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_trans h3 h4) 1)

end LibAccW67Virt

#print axioms LibAccW67Virt.add_assoc'
#print axioms LibAccW67Virt.sumX_app
#print axioms LibAccW67Virt.sumX_congrA
#print axioms LibAccW67Virt.sg_xor
#print axioms LibAccW67Virt.sg_ne
#print axioms LibAccW67Virt.sg_sum_zero
#print axioms LibAccW67Virt.evS_mulS
#print axioms LibAccW67Virt.evS_eqS
#print axioms LibAccW67Virt.len_eqS
#print axioms LibAccW67Virt.anyL_intro
#print axioms LibAccW67Virt.anyL_elim
#print axioms LibAccW67Virt.sel_eq
#print axioms LibAccW67Virt.evS_Dall
#print axioms LibAccW67Virt.len_Dall
#print axioms LibAccW67Virt.rep_B
#print axioms LibAccW67Virt.orth_zero
#print axioms LibAccW67Virt.cntL_monoA
#print axioms LibAccW67Virt.uniq
#print axioms LibAccW67Virt.cnt_D
#print axioms LibAccW67Virt.L2_addR
#print axioms LibAccW67Virt.L2_sumR
#print axioms LibAccW67Virt.L2_term
#print axioms LibAccW67Virt.wT_eq
#print axioms LibAccW67Virt.cnt_nT2
#print axioms LibAccW67Virt.nT2_mono
#print axioms LibAccW67Virt.nT2_or
#print axioms LibAccW67Virt.nT2_true
#print axioms LibAccW67Virt.nT2_pos
#print axioms LibAccW67Virt.win2
#print axioms LibAccW67Virt.fk_exp

#print axioms LibAccW67Virt.add_z0
#print axioms LibAccW67Virt.mul_add'
#print axioms LibAccW67Virt.add_mul'
#print axioms LibAccW67Virt.mul_assoc'
#print axioms LibAccW67Virt.mul_comm'
#print axioms LibAccW67Virt.mul_z1
#print axioms LibAccW67Virt.mul_z0
#print axioms LibAccW67Virt.sumX_map
#print axioms LibAccW67Virt.sumX_congr
#print axioms LibAccW67Virt.sumX_add
#print axioms LibAccW67Virt.sumX_smul
#print axioms LibAccW67Virt.allX_len
#print axioms LibAccW67Virt.sumX_neg
#print axioms LibAccW67Virt.lenL_app
#print axioms LibAccW67Virt.len_scl
#print axioms LibAccW67Virt.len_tms
#print axioms LibAccW67Virt.len_mulS
#print axioms LibAccW67Virt.evS_app
#print axioms LibAccW67Virt.evS_scl
#print axioms LibAccW67Virt.evS_tms
#print axioms LibAccW67Virt.eqZ_poly
#print axioms LibAccW67Virt.anyL_app
#print axioms LibAccW67Virt.anyL_map
#print axioms LibAccW67Virt.evS_LS
#print axioms LibAccW67Virt.evS_Dc
#print axioms LibAccW67Virt.add5
#print axioms LibAccW67Virt.six
#print axioms LibAccW67Virt.B_vals
#print axioms LibAccW67Virt.cntL_app
#print axioms LibAccW67Virt.cntL_map
#print axioms LibAccW67Virt.cntL_false
#print axioms LibAccW67Virt.cntL_or
#print axioms LibAccW67Virt.cntL_congr
