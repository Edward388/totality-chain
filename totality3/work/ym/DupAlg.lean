/-
  ym/DupAlg — T45, cycle 55 (Lad2, any finite gauge group): algebra of the duplicated system.

    fst_swap, snd_swap       the projections of a swapped pair field
    getO_map, dep_fst/snd    a function of one copy depends on the same links
    prodW_prod               Π_i w_i(x) w_i(x') = Π_i w_i(x) · Π_i w_i(x')
    Zdup0                    Ẑ_0 = Z_0²
    ZdupW                    Ẑ_W = 2 (Z_pq Z_0 − Z_p Z_q)  for χ = (U_p(x) − U_p(x'))(U_q(x) − U_q(x'))
  Here Z_X = Σ_x X(x) Π_{i∈M} w_i(x) and hats are the same sums over duplicated fields with weights w_i(x) w_i(x').

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Join

namespace DupAlg

open YMChain LinkFactor MaskSum Closure Factor Seeds Indep PosRatio Dup

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem fst_swap (y : List (G × G)) : fstL (swapL y) = sndL y := by
  induction y with
  | nil => rfl
  | cons a y ih => show a.2 :: fstL (swapL y) = a.2 :: sndL y; rw [ih]

theorem snd_swap (y : List (G × G)) : sndL (swapL y) = fstL y := by
  induction y with
  | nil => rfl
  | cons a y ih => show a.1 :: sndL (swapL y) = a.1 :: fstL y; rw [ih]

theorem getO_map {A B : Type} (g : A → B) : ∀ (y : List A) (l : Nat), getO (y.map g) l = (getO y l).map g
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: y, l + 1 => getO_map g y l

theorem dep_fst (S : List Bool) (φ : List G → R) (h : depOn S φ) : depOn S (fun y : List (G × G) => φ (fstL y)) :=
  fun y y' hyy => h _ _ (fun l hl => by
    show getO (y.map Prod.fst) l = getO (y'.map Prod.fst) l
    rw [getO_map, getO_map, hyy l hl])

theorem dep_snd (S : List Bool) (φ : List G → R) (h : depOn S φ) : depOn S (fun y : List (G × G) => φ (sndL y)) :=
  fun y y' hyy => h _ _ (fun l hl => by
    show getO (y.map Prod.snd) l = getO (y'.map Prod.snd) l
    rw [getO_map, getO_map, hyy l hl])

theorem prodW_prod (w : Nat → List G → R) (y : List (G × G)) : ∀ (k : Nat) (M : List Bool),
    prodW K (fun i y => K.mul (w i (fstL y)) (w i (sndL y))) k M y
      = K.mul (prodW K w k M (fstL y)) (prodW K w k M (sndL y))
  | _, [] => (K.one_mul _).symm
  | k, b :: M => by
    show K.mul (if b = true then K.mul (w k (fstL y)) (w k (sndL y)) else K.one) (prodW K _ (k + 1) M y)
      = K.mul (K.mul (if b = true then w k (fstL y) else K.one) (prodW K w (k + 1) M (fstL y)))
          (K.mul (if b = true then w k (sndL y) else K.one) (prodW K w (k + 1) M (sndL y)))
    rw [prodW_prod w y (k + 1) M]
    have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
      rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
    rw [mul4]
    cases b
    · show K.mul K.one _ = K.mul (K.mul K.one K.one) _; rw [K.one_mul, K.one_mul, K.one_mul]
    · rfl

section
variable (els : List G) (L : Nat) (w : Nat → List G → R) (M : List Bool)

def Zx (X : List G → R) : R := sumK K (fun x => K.mul (X x) (prodW K w 0 M x)) (cfgs els L)

def What : Nat → List (G × G) → R := fun i y => K.mul (w i (fstL y)) (w i (sndL y))

theorem Zdup0 :
    sumK K (fun y => prodW K (What K w) 0 M y) (cfgs (pairs els) L)
      = K.mul (Zx K els L w M (fun _ => K.one)) (Zx K els L w M (fun _ => K.one)) := by
  show sumK K (fun y => prodW K (fun i y => K.mul (w i (fstL y)) (w i (sndL y))) 0 M y) _ = _
  rw [sumK_ext K _ _ (fun y => prodW_prod K w y 0 M), dup_factor K els L (prodW K w 0 M) (prodW K w 0 M)]
  unfold Zx
  rw [sumK_ext K _ _ (fun x => K.one_mul (prodW K w 0 M x))]

theorem ZdupW (Up Uq : List G → R) :
    let D := K.add (K.mul (Zx K els L w M (fun x => K.mul (Up x) (Uq x))) (Zx K els L w M (fun _ => K.one)))
      (K.neg (K.mul (Zx K els L w M Up) (Zx K els L w M Uq)))
    sumK K (fun y => K.mul (K.mul (K.add (Up (fstL y)) (K.neg (Up (sndL y)))) (K.add (Uq (fstL y)) (K.neg (Uq (sndL y)))))
        (prodW K (What K w) 0 M y)) (cfgs (pairs els) L) = K.add D D := by
  intro D
  have nm := Signed.neg_mul' K
  have nn := Signed.neg_neg' K
  have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
    rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
  -- pointwise expansion into four single-copy products
  have pt : ∀ y : List (G × G),
      K.mul (K.mul (K.add (Up (fstL y)) (K.neg (Up (sndL y)))) (K.add (Uq (fstL y)) (K.neg (Uq (sndL y)))))
        (prodW K (What K w) 0 M y)
      = K.add (K.add (K.mul (K.mul (K.mul (Up (fstL y)) (Uq (fstL y))) (prodW K w 0 M (fstL y))) (K.mul K.one (prodW K w 0 M (sndL y))))
                (K.neg (K.mul (K.mul (Up (fstL y)) (prodW K w 0 M (fstL y))) (K.mul (Uq (sndL y)) (prodW K w 0 M (sndL y))))))
          (K.add (K.neg (K.mul (K.mul (Uq (fstL y)) (prodW K w 0 M (fstL y))) (K.mul (Up (sndL y)) (prodW K w 0 M (sndL y)))))
                (K.mul (K.mul K.one (prodW K w 0 M (fstL y))) (K.mul (K.mul (Up (sndL y)) (Uq (sndL y))) (prodW K w 0 M (sndL y))))) := by
    intro y
    show K.mul _ (prodW K (fun i y => K.mul (w i (fstL y)) (w i (sndL y))) 0 M y) = _
    rw [prodW_prod K w y 0 M]
    generalize Up (fstL y) = a
    generalize Up (sndL y) = a'
    generalize Uq (fstL y) = b
    generalize Uq (sndL y) = b'
    generalize prodW K w 0 M (fstL y) = W
    generalize prodW K w 0 M (sndL y) = W'
    rw [DetChain.right_distrib, K.distrib, K.distrib, DetChain.right_distrib, DetChain.right_distrib, DetChain.right_distrib]
    congr 1
    · congr 1
      · rw [K.one_mul, ← K.mul_assoc]
      · rw [K.mul_comm a (K.neg b'), nm b' a, nm (K.mul b' a) (K.mul W W'), K.mul_comm b' a, mul4]
    · congr 1
      · rw [nm a' b, nm (K.mul a' b) (K.mul W W'), K.mul_comm a' b, mul4]
      · rw [nm a' (K.neg b'), K.mul_comm a' (K.neg b'), nm b' a', nn, K.one_mul, K.mul_comm b' a',
          K.mul_comm (K.mul a' b') (K.mul W W'), K.mul_assoc, K.mul_comm W' (K.mul a' b')]
  rw [sumK_ext K _ _ pt, sumK_add, sumK_add, sumK_add, WilsonBound.sumK_neg, WilsonBound.sumK_neg]
  rw [dup_factor K els L (fun x => K.mul (K.mul (Up x) (Uq x)) (prodW K w 0 M x)) (fun x => K.mul K.one (prodW K w 0 M x)),
    dup_factor K els L (fun x => K.mul (Up x) (prodW K w 0 M x)) (fun x => K.mul (Uq x) (prodW K w 0 M x)),
    dup_factor K els L (fun x => K.mul (Uq x) (prodW K w 0 M x)) (fun x => K.mul (Up x) (prodW K w 0 M x)),
    dup_factor K els L (fun x => K.mul K.one (prodW K w 0 M x)) (fun x => K.mul (K.mul (Up x) (Uq x)) (prodW K w 0 M x))]
  show K.add (K.add (K.mul (Zx K els L w M _) (Zx K els L w M _)) (K.neg (K.mul (Zx K els L w M Up) (Zx K els L w M Uq))))
      (K.add (K.neg (K.mul (Zx K els L w M Uq) (Zx K els L w M Up))) (K.mul (Zx K els L w M (fun _ => K.one)) (Zx K els L w M _))) = _
  rw [K.mul_comm (Zx K els L w M Uq), K.add_comm (K.neg _) (K.mul (Zx K els L w M (fun _ => K.one)) _),
    K.mul_comm (Zx K els L w M (fun _ => K.one))]

end

end DupAlg

#print axioms DupAlg.prodW_prod
#print axioms DupAlg.Zdup0
#print axioms DupAlg.ZdupW
