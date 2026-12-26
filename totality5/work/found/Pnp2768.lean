/-
  T330 piece 2768. found/Pnp2768 -- H67 path (i), piece K6f-21e2: choosing the first disagreement as formulas.
  firstD f V d ys of Pnp2640 returns the first point of ys where V disagrees with f, or d. It equals firstB on the
  disagreement bits xor (votes y V) (f y) (firstD_B). firstB is a chain of bitwise multiplexers muxB, and muxF writes
  the same multiplexer as formulas over a selector formula D, constant point bits and earlier formulas; firstF builds
  the whole chain from the selector formulas Ds (ev_firstF). When every point and d have length k the multiplexer is
  exactly cond (muxB_eq, firstB_len), so the formulas of firstF evaluate to firstB of the evaluated selectors.
    * beq_xor, cond_neg, firstB, firstD_B, muxB, muxB_eq, firstB_len, muxF, ev_muxF, firstF, ev_firstF.
  CIC dependence: none.
-/
import found.Pnp2767
namespace Found.Pnp2768
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2700 (cstF)
open Found.Pnp2600 (votes)

theorem beq_xor (a b : Bool) : Nat.beq (cond a 1 0) (cond b 1 0) = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem cond_neg {A : Type} (x : Bool) (p q : A) : cond (!x) p q = cond x q p := by cases x <;> rfl

/-- The first point whose selector is on, or d. -/
def firstB (d : List Bool) : List Bool -> List (List Bool) -> List Bool
  | [], [] => d
  | [], _ :: _ => d
  | _ :: _, [] => d
  | b :: bs, y :: ys => cond b y (firstB d bs ys)

/-- **firstD is firstB on the disagreement bits.** -/
theorem firstD_B (f : List Bool -> Bool) (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) :
    forall ys : List (List Bool), Found.Pnp2640.firstD f V d ys = firstB d (mapL (fun y => xor (votes y V) (f y)) ys) ys
  | [] => rfl
  | y :: ys => by
    show cond (Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)) (Found.Pnp2640.firstD f V d ys) y =
      cond (xor (votes y V) (f y)) y (firstB d (mapL (fun y => xor (votes y V) (f y)) ys) ys)
    rw [beq_xor, cond_neg, firstD_B f V d ys]

/-- Bitwise multiplexer: bit c of y when b, bit of r otherwise. -/
def muxB (b : Bool) : List Bool -> List Bool -> List Bool
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | c :: y, r0 :: r => cond c (b || r0) (!b && r0) :: muxB b y r

theorem muxB_eq (b : Bool) : forall y r : List Bool, y.length = r.length -> muxB b y r = cond b y r
  | [], [], _ => by cases b <;> rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | c :: y, r0 :: r, h => by
    show cond c (b || r0) (!b && r0) :: muxB b y r = cond b (c :: y) (r0 :: r)
    rw [muxB_eq b y r (Nat.succ.inj h)]
    cases b <;> cases c <;> cases r0 <;> rfl

theorem firstB_len (k : Nat) (d : List Bool) (hd : d.length = k) : forall (bs : List Bool) (ys : List (List Bool)),
    (forall y, List.Mem y ys -> y.length = k) -> (firstB d bs ys).length = k
  | [], [], _ => hd
  | [], _ :: _, _ => hd
  | _ :: _, [], _ => hd
  | b :: bs, y :: ys, hy => by
    show (cond b y (firstB d bs ys)).length = k
    cases b with
    | true => exact hy y (.head _)
    | false => exact firstB_len k d hd bs ys (fun z hz => hy z (.tail _ hz))

/-- The multiplexer as formulas. -/
def muxF (D : V) : List Bool -> List V -> List V
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | c :: y, r0 :: r => cond c (FmV.or D r0) (FmV.and (FmV.neg D) r0) :: muxF D y r

theorem ev_muxF (e : Sum Nat Nat -> Bool) (D : V) : forall (y : List Bool) (r : List V),
    mapL (evV e) (muxF D y r) = muxB (evV e D) y (mapL (evV e) r)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: y, r0 :: r => by
    show evV e (cond c (FmV.or D r0) (FmV.and (FmV.neg D) r0)) :: mapL (evV e) (muxF D y r) =
      cond c (evV e D || evV e r0) (!(evV e D) && evV e r0) :: muxB (evV e D) y (mapL (evV e) r)
    rw [ev_muxF e D y r]
    cases c <;> rfl

/-- The chain of multiplexers as formulas. -/
def firstF (d : List Bool) : List V -> List (List Bool) -> List V
  | [], [] => cstF d
  | [], _ :: _ => cstF d
  | _ :: _, [] => cstF d
  | D :: Ds, y :: ys => muxF D y (firstF d Ds ys)

/-- **The formulas of firstF evaluate to firstB of the evaluated selectors.** -/
theorem ev_firstF (e : Sum Nat Nat -> Bool) (k : Nat) (d : List Bool) (hd : d.length = k) :
    forall (Ds : List V) (ys : List (List Bool)), (forall y, List.Mem y ys -> y.length = k) ->
    mapL (evV e) (firstF d Ds ys) = firstB d (mapL (evV e) Ds) ys
  | [], [], _ => Found.Pnp2700.mapL_cstF e d
  | [], _ :: _, _ => Found.Pnp2700.mapL_cstF e d
  | _ :: _, [], _ => Found.Pnp2700.mapL_cstF e d
  | D :: Ds, y :: ys, hy => by
    have hy' : forall z, List.Mem z ys -> z.length = k := fun z hz => hy z (.tail _ hz)
    show mapL (evV e) (muxF D y (firstF d Ds ys)) = cond (evV e D) y (firstB d (mapL (evV e) Ds) ys)
    rw [ev_muxF, ev_firstF e k d hd Ds ys hy']
    apply muxB_eq
    rw [hy y (.head _), firstB_len k d hd _ ys hy']

end Found.Pnp2768

#print axioms Found.Pnp2768.beq_xor
#print axioms Found.Pnp2768.cond_neg
#print axioms Found.Pnp2768.firstD_B
#print axioms Found.Pnp2768.muxB_eq
#print axioms Found.Pnp2768.firstB_len
#print axioms Found.Pnp2768.ev_muxF
#print axioms Found.Pnp2768.ev_firstF
