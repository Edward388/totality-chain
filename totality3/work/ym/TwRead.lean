/-
  ym/TwRead — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 13): the four readings of one box with a phase
  in every direction, all sides 2^D.
  WW is the product over the modes (i, j, k) of three directions of the determinant of the closed chain in the fourth.
    s12, s23, s34   neighbouring directions may be exchanged (ym/RingSwap for the last two)
    rd1, rd2, rd3   **so every direction may be read as the chain**
    up_all          the list of indices of ym/TwShell runs once through 0, …, 2h − 1
    cube            the product over the three indices is the mode (0,0,0) times the product over the shells
    box             **WW = (dt m₀ n + 2 − 2 cos θ) ∏ (dt m n + 2 − 2 cos θ), the product over the shells of ym/TwShell**, n = 2^D = 2h
  The numbers 2 cos and 2 sin with their rules are hypotheses, as in ym/RingSwap and ym/TwShell.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwChain

namespace TwRead

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open BoxModes (pr_li)
open TwShell (sb sb_eq en2 up sh ms cube_eq)
open RingSwap (pn pn_cg pn_ad pn_sw swap)

variable {R : Type} (K : DetChain.CRing R)

/-! ## the readings -/

def WW (u : R) (c1 c2 c3 c4 : Nat → Nat → R) (D : Nat) : R :=
  pn K (fun i => pn K (fun j => pn K (fun k => K.add (ch K (K.add (K.add (K.add u (K.neg (c1 D i))) (K.neg (c2 D j))) (K.neg (c3 D k))) (2 ^ D)) (K.neg (c4 0 0))) (2 ^ D)) (2 ^ D)) (2 ^ D)

theorem cm (u x y : R) : K.add (K.add u (K.neg x)) (K.neg y) = K.add (K.add u (K.neg y)) (K.neg x) := by lib_ring

/-- the rules for the numbers 2 cos((θ + 2π i)/2^j) -/
structure Cs (c : Nat → Nat → R) : Prop where
  sq : ∀ j i, i < 2 ^ j → c j i = K.add (K.mul (c (j + 1) i) (c (j + 1) i)) (K.neg (tw K))
  hf : ∀ j i, i < 2 ^ j → c (j + 1) (2 ^ j + i) = K.neg (c (j + 1) i)

variable (u : R) (c1 c2 c3 c4 : Nat → Nat → R) (D : Nat)

theorem s12 : WW K u c1 c2 c3 c4 D = WW K u c2 c1 c3 c4 D := by
  unfold WW
  rw [pn_sw]
  exact pn_cg K _ _ _ (fun i _ => pn_cg K _ _ _ (fun j _ => pn_cg K _ _ _ (fun k _ => by rw [cm K u (c1 D j) (c2 D i)])))

theorem s23 : WW K u c1 c2 c3 c4 D = WW K u c1 c3 c2 c4 D := by
  unfold WW
  refine pn_cg K _ _ _ (fun i _ => ?_)
  show pn K (fun j => pn K _ (2 ^ D)) (2 ^ D) = _
  rw [pn_sw]
  exact pn_cg K _ _ _ (fun j _ => pn_cg K _ _ _ (fun k _ => by rw [cm K (K.add u (K.neg (c1 D i))) (c2 D k) (c3 D j)]))

theorem s34 (h3 : Cs K c3) (h4 : Cs K c4) : WW K u c1 c2 c3 c4 D = WW K u c1 c2 c4 c3 D :=
  pn_cg K _ _ _ (fun i _ => pn_cg K _ _ _ (fun j _ => swap K c3 h3.sq h3.hf c4 h4.sq h4.hf (K.add (K.add u (K.neg (c1 D i))) (K.neg (c2 D j))) D D))

/-- **the third direction as the chain** -/
theorem rd3 (h3 : Cs K c3) (h4 : Cs K c4) : WW K u c1 c2 c3 c4 D = WW K u c1 c2 c4 c3 D := s34 K u c1 c2 c3 c4 D h3 h4

/-- **the second direction as the chain** -/
theorem rd2 (h2 : Cs K c2) (h4 : Cs K c4) : WW K u c1 c2 c3 c4 D = WW K u c1 c3 c4 c2 D :=
  (s23 K u c1 c2 c3 c4 D).trans (s34 K u c1 c3 c2 c4 D h2 h4)

/-- **the first direction as the chain** -/
theorem rd1 (h1 : Cs K c1) (h4 : Cs K c4) : WW K u c1 c2 c3 c4 D = WW K u c2 c3 c4 c1 D :=
  (s12 K u c1 c2 c3 c4 D).trans (rd2 K u c2 c1 c3 c4 D h1 h4)

/-! ## the indices -/

theorem bq : ∀ n, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => bq n

theorem bn : ∀ j r, Nat.beq j (j + r + 1) = false
  | 0, _ => rfl
  | j + 1, r => by
    have e : j + 1 + r + 1 = (j + r + 1) + 1 := by lib_nat
    rw [e]
    exact bn j r

theorem up_pn (g : Nat → R) (h : Nat) : ∀ J r, h = J + 1 + r →
    K.mul (pr K g (up (en2 h) J)) (pn K (fun i => g (J + 1 + i)) (r + r + 1)) = pn K g (h + h)
  | 0, r, e => by
    have q : h + h = 1 + (r + r + 1) := by
      rw [e]
      lib_nat
    rw [q, pn_ad K g 1 (r + r + 1)]
    show K.mul (K.mul (g 0) K.one) (pn K (fun i => g (1 + i)) (r + r + 1)) = K.mul (K.mul K.one (g 0)) (pn K (fun i => g (1 + i)) (r + r + 1))
    lib_ring
  | J + 1, r, e => by
    have e' : h = J + 1 + (r + 1) := by
      rw [e]
      lib_nat
    have b : en2 h (J + 1) = [J + 1, J + 1 + (r + r + 2)] := by
      have x : Nat.beq (J + 1) h = false := by
        rw [e']
        exact bn (J + 1) r
      have y : h + h = J + 1 + (r + r + 2) + (J + 1) := by
        rw [e]
        lib_nat
      unfold en2
      rw [x, y]
      show [J + 1, sb (J + 1 + (r + r + 2) + (J + 1)) (J + 1)] = _
      rw [sb_eq]
    have s : r + 1 + (r + 1) + 1 = 1 + (r + r + 1) + 1 := by lib_nat
    rw [← up_pn g h J (r + 1) e', s]
    show K.mul (pr K g (up (en2 h) J ++ en2 h (J + 1))) _ = K.mul _ (K.mul (pn K (fun i => g (J + 1 + i)) (1 + (r + r + 1))) (g (J + 1 + (1 + (r + r + 1)))))
    rw [b, pr_app, pn_ad K (fun i => g (J + 1 + i)) 1 (r + r + 1)]
    have t : pn K (fun i => g (J + 1 + (1 + i))) (r + r + 1) = pn K (fun i => g (J + 1 + 1 + i)) (r + r + 1) :=
      pn_cg K _ _ _ (fun i _ => congrArg g (by lib_nat))
    have t' : J + 1 + (1 + (r + r + 1)) = J + 1 + (r + r + 2) := by lib_nat
    show K.mul (K.mul (pr K g (up (en2 h) J)) (K.mul (g (J + 1)) (K.mul (g (J + 1 + (r + r + 2))) K.one))) (pn K (fun i => g (J + 1 + 1 + i)) (r + r + 1)) =
      K.mul (pr K g (up (en2 h) J)) (K.mul (K.mul (K.mul K.one (g (J + 1))) (pn K (fun i => g (J + 1 + (1 + i))) (r + r + 1))) (g (J + 1 + (1 + (r + r + 1)))))
    rw [t, t']
    generalize pn K (fun i => g (J + 1 + 1 + i)) (r + r + 1) = p
    generalize g (J + 1 + (r + r + 2)) = x
    generalize g (J + 1) = y
    generalize pr K g (up (en2 h) J) = z
    lib_ring

/-- **every index once** -/
theorem up_all (g : Nat → R) (k : Nat) : pr K g (up (en2 (k + 1)) (k + 1)) = pn K g (k + 1 + (k + 1)) := by
  rw [← up_pn K g (k + 1) k 0 rfl]
  have b : en2 (k + 1) (k + 1) = [k + 1] := by
    unfold en2
    rw [bq]
  show pr K g (up (en2 (k + 1)) k ++ en2 (k + 1) (k + 1)) = K.mul _ (K.mul K.one (g (k + 1)))
  rw [b, pr_app]
  show K.mul _ (K.mul (g (k + 1)) K.one) = _
  lib_ring

theorem pr_cg {A : Type} (f g : A → R) (h : ∀ a, f a = g a) : ∀ l : List A, pr K f l = pr K g l
  | [] => rfl
  | a :: l => by
    show K.mul (f a) (pr K f l) = K.mul (g a) (pr K g l)
    rw [h a, pr_cg f g h l]

theorem pr_tri {A B : Type} (F : A → A → A → B) (g : B → R) (X Y Z : List A) :
    GaussLoss.pr K g (BoxModes.tri F X Y Z) = GaussLoss.pr K (fun a => GaussLoss.pr K (fun b => GaussLoss.pr K (fun c => g (F a b c)) Z) Y) X := by
  unfold BoxModes.tri
  rw [pr_li]
  refine pr_cg K _ _ (fun a => ?_) X
  rw [pr_li]
  exact pr_cg K _ _ (fun b => pr_mp K _ g Z) Y

/-- **the product over three indices as a product over shells** -/
theorem cube {B : Type} (F : Nat → Nat → Nat → B) (g : B → R) (k : Nat) :
    pn K (fun a => pn K (fun b => pn K (fun c => g (F a b c)) (k + 1 + (k + 1))) (k + 1 + (k + 1))) (k + 1 + (k + 1)) =
    K.mul (g (F 0 0 0)) (pr K g (flat (sh (en2 (k + 1)) F) (k + 1))) := by
  rw [← cube_eq K (en2 (k + 1)) F g (k + 1), pr_tri, up_all]
  refine pn_cg K _ _ _ (fun a _ => ?_)
  rw [up_all]
  exact pn_cg K _ _ _ (fun b _ => (up_all K _ k).symm)

/-- **the box as shells** -/
theorem box (A B C : Nat → R) (hA : ∀ i, i < 2 ^ D → K.mul (A i) (A i) = K.add (tw K) (K.neg (c1 D i))) (hB : ∀ i, i < 2 ^ D → K.mul (B i) (B i) = K.add (tw K) (K.neg (c2 D i)))
    (hC : ∀ i, i < 2 ^ D → K.mul (C i) (C i) = K.add (tw K) (K.neg (c3 D i))) (k : Nat) (e : k + 1 + (k + 1) = 2 ^ D) :
    WW K (K.add (fo K) (fo K)) c1 c2 c3 c4 D =
      K.mul (K.add (dt K (ms K A B C 0 0 0) (2 ^ D)) (K.add (tw K) (K.neg (c4 0 0))))
        (pr K (fun m => K.add (dt K m (2 ^ D)) (K.add (tw K) (K.neg (c4 0 0)))) (flat (sh (en2 (k + 1)) (ms K A B C)) (k + 1))) := by
  have q := cube K (ms K A B C) (fun m => K.add (dt K m (2 ^ D)) (K.add (tw K) (K.neg (c4 0 0)))) k
  rw [e] at q
  refine Eq.trans ?_ q
  refine pn_cg K _ _ _ (fun i hi => pn_cg K _ _ _ (fun j hj => pn_cg K _ _ _ (fun l hl => ?_)))
  have x : K.add (K.add (K.add (K.add (fo K) (fo K)) (K.neg (c1 D i))) (K.neg (c2 D j))) (K.neg (c3 D l)) = K.add (tw K) (ms K A B C i j l) := by
    unfold ms
    rw [hA i hi, hB j hj, hC l hl]
    unfold fo
    generalize tw K = t
    lib_ring
  rw [x]
  show _ = K.add (K.add (ch K (K.add (tw K) (ms K A B C i j l)) (2 ^ D)) (K.neg (tw K))) (K.add (tw K) (K.neg (c4 0 0)))
  generalize ch K (K.add (tw K) (ms K A B C i j l)) (2 ^ D) = y
  generalize tw K = t
  lib_ring

end TwRead
#print axioms TwRead.cm
#print axioms TwRead.s12
#print axioms TwRead.s23
#print axioms TwRead.s34
#print axioms TwRead.rd3
#print axioms TwRead.rd2
#print axioms TwRead.rd1
#print axioms TwRead.bq
#print axioms TwRead.bn
#print axioms TwRead.up_pn
#print axioms TwRead.up_all
#print axioms TwRead.pr_cg
#print axioms TwRead.pr_tri
#print axioms TwRead.cube
#print axioms TwRead.box
