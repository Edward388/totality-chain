/-
  lib/acc/AccWalshD.lean — T46 shared library, P vs NP cell 5' (round 285, W37 tool (a) with an AND layer).
  Designed to avoid W38 (the MOD_2 layer is used exactly) and the scope gap of AccWalsh3 (AND gates allowed):
  depth-3 formulas MOD_3 ∘ AND_d ∘ MOD_2, g(x) = Σ_e c_e · Π_{S ∈ Ss_e} χ_S(x) with |Ss_e| = d. Multiplicativity
  ε_{S ⊕ U} = ε_S ε_U (eps_xor) expands 2^d · Π χ_S = Σ_{B ⊆ Ss} (−1)^{|B|} ε_{⊕B} (expand); so the Walsh
  coefficient of g at T vanishes unless T is one of the ≤ 2^d atoms ⊕B of some term (walsh_atom). walsh_and_d: a
  MOD_3 ∘ AND_d ∘ MOD_2 formula for AND_n has every T ∈ {0,1}^n among its atoms, hence ≥ 2^n / 2^d terms.
    xorL, eps_cons, eps_xor, len_xor, appE, negE, exp, sumE, sumE_app, sumE_neg, chiP, AllLenE, allLen_app,
    allLen_neg, allLen_exp, expand, NoAtom, walsh_sumE, gD, EntOK, NoAtomG, walsh_atom, walsh_and_d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWalsh3

namespace LibAccWalshD
open LibAccFpDeg LibAccModqPadG LibAccWalsh3

def xorL : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: S, b :: U => pxor a b :: xorL S U

theorem eps_cons (a c : Bool) (S x : List Bool) : eps (a :: S) (c :: x) = cond (a && c) (- eps S x) (eps S x) := by
  show cond (pxor (a && c) (ip S x)) (-1) 1 = cond (a && c) (- cond (ip S x) (-1) 1) (cond (ip S x) (-1) 1)
  cases a <;> cases c <;> cases ip S x <;> rfl

theorem eps_nil (x : List Bool) : eps [] x = 1 := rfl
theorem eps_xnil : ∀ S : List Bool, eps S [] = 1
  | [] => rfl
  | _ :: _ => rfl

/-- **ε_{S ⊕ U} = ε_S · ε_U.** -/
theorem eps_xor : ∀ (S U x : List Bool), S.length = U.length → eps (xorL S U) x = eps S x * eps U x
  | [], [], x, _ => by show (1 : Int) = 1 * eps [] x; rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | a :: S, b :: U, [], _ => by rw [eps_xnil, eps_xnil, eps_xnil]; rfl
  | a :: S, b :: U, c :: x, h => by
    have ih := eps_xor S U x (Nat.succ.inj h)
    show eps (pxor a b :: xorL S U) (c :: x) = _
    rw [eps_cons, eps_cons, eps_cons, ih]
    generalize eps S x = e1; generalize eps U x = e2
    cases a <;> cases b <;> cases c <;> dsimp only [pxor, and, not, cond] <;> lib_int

theorem len_xor : ∀ (S U : List Bool) (n : Nat), S.length = n → U.length = n → (xorL S U).length = n
  | [], _, _, h, _ => h
  | _ :: _, [], _, h1, h2 => Nat.noConfusion (h1.trans h2.symm)
  | _ :: S, _ :: U, n + 1, h1, h2 => congrArg (· + 1) (len_xor S U n (Nat.succ.inj h1) (Nat.succ.inj h2))
  | _ :: _, _ :: _, 0, h1, _ => Nat.noConfusion h1

def appE : List (List Bool × Int) → List (List Bool × Int) → List (List Bool × Int)
  | [], B => B
  | e :: A, B => e :: appE A B

def negE (S : List Bool) : List (List Bool × Int) → List (List Bool × Int)
  | [] => []
  | (U, s) :: A => (xorL S U, -s) :: negE S A

/-- atoms of a product of parities Ss: all ⊕B with signs (−1)^{|B|}. -/
def exp (n : Nat) : List (List Bool) → List (List Bool × Int)
  | [] => [(zeros n, 1)]
  | S :: Ss => appE (exp n Ss) (negE S (exp n Ss))

def sumE : List (List Bool × Int) → List Bool → Int
  | [], _ => 0
  | (U, s) :: A, x => s * eps U x + sumE A x

theorem sumE_app (x : List Bool) : ∀ A B, sumE (appE A B) x = sumE A x + sumE B x
  | [], B => by show sumE B x = 0 + sumE B x; generalize sumE B x = a; lib_int
  | (U, s) :: A, B => by
    show s * eps U x + sumE (appE A B) x = (s * eps U x + sumE A x) + sumE B x
    rw [sumE_app x A B]; generalize s * eps U x = a; generalize sumE A x = b; generalize sumE B x = c; lib_int

def AllLenE (n : Nat) : List (List Bool × Int) → Prop
  | [] => True
  | (U, _) :: A => U.length = n ∧ AllLenE n A

theorem sumE_neg (n : Nat) (S x : List Bool) (hS : S.length = n) :
    ∀ A, AllLenE n A → sumE (negE S A) x = - (eps S x * sumE A x)
  | [], _ => by show (0 : Int) = - (eps S x * 0); generalize eps S x = a; lib_int
  | (U, s) :: A, ⟨hU, hA⟩ => by
    show (-s) * eps (xorL S U) x + sumE (negE S A) x = - (eps S x * (s * eps U x + sumE A x))
    rw [eps_xor S U x (hS.trans hU.symm), sumE_neg n S x hS A hA]
    generalize eps S x = a; generalize eps U x = b; generalize sumE A x = c; lib_int

theorem allLen_app (n : Nat) : ∀ A B, AllLenE n A → AllLenE n B → AllLenE n (appE A B)
  | [], _, _, hB => hB
  | (_, _) :: A, B, ⟨h1, h2⟩, hB => ⟨h1, allLen_app n A B h2 hB⟩

theorem allLen_neg (n : Nat) (S : List Bool) (hS : S.length = n) : ∀ A, AllLenE n A → AllLenE n (negE S A)
  | [], _ => True.intro
  | (U, _) :: A, ⟨h1, h2⟩ => ⟨len_xor S U n hS h1, allLen_neg n S hS A h2⟩

def AllLenS (n : Nat) : List (List Bool) → Prop
  | [] => True
  | S :: Ss => S.length = n ∧ AllLenS n Ss

theorem allLen_exp (n : Nat) : ∀ Ss, AllLenS n Ss → AllLenE n (exp n Ss)
  | [], _ => ⟨len_zeros n, True.intro⟩
  | S :: Ss, ⟨h1, h2⟩ => allLen_app n _ _ (allLen_exp n Ss h2) (allLen_neg n S h1 _ (allLen_exp n Ss h2))

def chiP : List (List Bool) → List Bool → Int
  | [], _ => 1
  | S :: Ss, x => chi S x * chiP Ss x

/-- **2^d · Π χ_S = Σ_{atoms} sign · ε_atom.** -/
theorem expand (n : Nat) (x : List Bool) : ∀ Ss, AllLenS n Ss → P2 Ss.length * chiP Ss x = sumE (exp n Ss) x
  | [], _ => by show (1 : Int) * 1 = 1 * eps (zeros n) x + 0; rw [eps_zeros]; rfl
  | S :: Ss, ⟨h1, h2⟩ => by
    have ih := expand n x Ss h2
    show 2 * P2 Ss.length * (chi S x * chiP Ss x) = sumE (appE (exp n Ss) (negE S (exp n Ss))) x
    rw [sumE_app, sumE_neg n S x h1 _ (allLen_exp n Ss h2), ← ih]
    have h := two_chi S x
    rw [show 2 * P2 Ss.length * (chi S x * chiP Ss x) = (2 * chi S x) * (P2 Ss.length * chiP Ss x) by
      generalize P2 Ss.length = a; generalize chi S x = b; generalize chiP Ss x = c; lib_int, h]
    generalize P2 Ss.length * chiP Ss x = a; generalize eps S x = b; lib_int

def NoAtom (T : List Bool) : List (List Bool × Int) → Prop
  | [] => True
  | (U, _) :: A => eqB U T = false ∧ NoAtom T A

theorem walsh_sumE (n : Nat) (T : List Bool) (hT : T.length = n) :
    ∀ A, AllLenE n A → NoAtom T A → sumV n (fun x => sumE A x * eps T x) = 0
  | [], _, _ => by
    rw [sumV_congr n _ (fun _ => (0 : Int)) (fun x _ => by show 0 * eps T x = 0; generalize eps T x = e; lib_int)]
    exact sumV_zero n
  | (U, s) :: A, ⟨hU, hA⟩, ⟨hne, hN⟩ => by
    rw [sumV_congr n _ (fun x => s * (eps U x * eps T x) + sumE A x * eps T x) (fun x _ => by
      show (s * eps U x + sumE A x) * eps T x = _
      generalize eps U x = a; generalize sumE A x = b; generalize eps T x = e; lib_int),
      sumV_add, sumV_mul, orth n U T hU hT, hne, walsh_sumE n T hT A hA hN]
    show s * 0 + 0 = (0 : Int); generalize s = a; lib_int

/-- a depth-3 MOD_3 ∘ AND_d ∘ MOD_2 sum. -/
def gD : List (List (List Bool) × Int) → List Bool → Int
  | [], _ => 0
  | (Ss, c) :: G, x => c * chiP Ss x + gD G x

def EntOK (n d : Nat) : List (List (List Bool) × Int) → Prop
  | [] => True
  | (Ss, _) :: G => Ss.length = d ∧ AllLenS n Ss ∧ EntOK n d G

def NoAtomG (n : Nat) (T : List Bool) : List (List (List Bool) × Int) → Prop
  | [] => True
  | (Ss, _) :: G => NoAtom T (exp n Ss) ∧ NoAtomG n T G

/-- **Walsh coefficients outside the atoms vanish: 2^d · ĝ(T) = 0.** -/
theorem walsh_atom (n d : Nat) (T : List Bool) (hT : T.length = n) :
    ∀ G, EntOK n d G → NoAtomG n T G → P2 d * sumV n (fun x => gD G x * eps T x) = 0
  | [], _, _ => by
    rw [sumV_congr n _ (fun _ => (0 : Int)) (fun x _ => by show 0 * eps T x = 0; generalize eps T x = e; lib_int),
      sumV_zero]
    generalize P2 d = a; lib_int
  | (Ss, c) :: G, ⟨hd, hS, hG⟩, ⟨hN, hNG⟩ => by
    have ih := walsh_atom n d T hT G hG hNG
    rw [← sumV_mul, sumV_congr n _ (fun x => c * (sumE (exp n Ss) x * eps T x) + P2 d * (gD G x * eps T x))
      (fun x _ => by
        show P2 d * ((c * chiP Ss x + gD G x) * eps T x) = _
        rw [← expand n x Ss hS, hd]
        generalize P2 d = a; generalize chiP Ss x = b; generalize gD G x = g; generalize eps T x = e; lib_int),
      sumV_add, sumV_mul, sumV_mul, walsh_sumE n T hT _ (allLen_exp n Ss hS) hN, ih]
    show c * 0 + 0 = (0 : Int); lib_int

/-- **A MOD_3 ∘ AND_d ∘ MOD_2 formula for AND_n has every T among its atoms (so ≥ 2^n / 2^d terms).** -/
theorem walsh_and_d (n d : Nat) (G : List (List (List Bool) × Int)) (hG : EntOK n d G)
    (hZ : ∀ x : List Bool, x.length = n → eqB x (ones n) = false → CongM 3 (gD G x) 0)
    (hO : ¬ CongM 3 (gD G (ones n)) 0)
    (T : List Bool) (hT : T.length = n) : ¬ NoAtomG n T G := by
  intro hN
  have hw := walsh_atom n d T hT G hG hN
  have hd : CongM 3 (sumV n (fun x => gD G x * eps T x))
      (sumV n (fun x => cond (eqB x (ones n)) (gD G (ones n) * eps T (ones n)) 0)) :=
    sumV_cm 3 n _ _ (fun x hx => by
      match h : eqB x (ones n) with
      | true =>
        have e := eqB_true x (ones n) h
        rw [e]; exact cm_refl 3 _
      | false =>
        show CongM 3 (gD G x * eps T x) 0
        exact cm_trans (cm_mul (hZ x hx h) (cm_refl 3 (eps T x))) (cm_of_eq (by generalize eps T x = e; lib_int)))
  rw [sumV_delta] at hd
  generalize sumV n (fun x => gD G x * eps T x) = W at hw hd
  generalize gD G (ones n) = g1 at hd hO
  have he := eps_sq T (ones n)
  generalize eps T (ones n) = e at hd he
  have hp := p2_cm3 d
  generalize P2 d = a at hw hp
  -- W ≡ a·a·W = a·0 ≡ 0, and W ≡ g1·e, so g1 ≡ g1·e·e ≡ 0
  have hW : CongM 3 W 0 := by
    have h1 : CongM 3 (a * a * W) (1 * W) := cm_mul hp (cm_refl 3 W)
    have h2 : a * a * W = a * (a * W) := by lib_int
    rw [h2, hw] at h1
    exact cm_trans (cm_trans (cm_of_eq (by lib_int : W = 1 * W)) (cm_symm h1)) (cm_of_eq (by lib_int))
  have h3 : CongM 3 (g1 * e * e) 0 :=
    cm_trans (cm_mul (cm_symm hd) (cm_refl 3 e)) (cm_trans (cm_mul hW (cm_refl 3 e)) (cm_of_eq (by lib_int)))
  have h4 : g1 = g1 * e * e := by rw [show g1 * e * e = g1 * (e * e) by lib_int, he]; lib_int
  exact hO (cm_trans (cm_of_eq h4) h3)

end LibAccWalshD

#print axioms LibAccWalshD.eps_cons
#print axioms LibAccWalshD.eps_nil
#print axioms LibAccWalshD.eps_xnil
#print axioms LibAccWalshD.eps_xor
#print axioms LibAccWalshD.len_xor
#print axioms LibAccWalshD.sumE_app
#print axioms LibAccWalshD.sumE_neg
#print axioms LibAccWalshD.allLen_app
#print axioms LibAccWalshD.allLen_neg
#print axioms LibAccWalshD.allLen_exp
#print axioms LibAccWalshD.expand
#print axioms LibAccWalshD.walsh_sumE
#print axioms LibAccWalshD.walsh_atom
#print axioms LibAccWalshD.walsh_and_d
