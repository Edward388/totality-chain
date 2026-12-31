/-
  ym/GaussSub — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 4): finite Gaussian sums in n variables and
  their invariance under orthogonal matrices, as the substitution asked in ym/SubLoss.
  Given a finite weighted sum in one variable which has the Gaussian moments up to the degree D (Eg), the points of n variables are the nested
  pairs Vc n, with the product weights.
    mo_ex     the product sum has the Gaussian moments of every monomial of total degree at most D
    ep_sub    the value of the substituted polynomial of ym/GaussSubst is the value at the image point
    ro_inv    **Σ f(O x) = Σ f(x) for a matrix O with orthonormal rows and a polynomial f of degree at most D**
    use_ro    the condition SubLoss.Use for the substitution x ↦ O x, if the functions in it are polynomials of degree at most D
    los_ro    so a kernel has the same bound of the loss in the rotated coordinates
  So a Gaussian kernel may be taken to coordinates in which its form is nearly diagonal without any cost in the density.  The existence of the
  sum in one variable is an assumption here, and the density between Gaussian and Haar sums is not treated.
  Over every commutative ring; los_ro over the rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaussRot
import ym.SubLoss

namespace GaussSub

open SU2Char Gauss GaussPoly GaussSubst GaussRot
open LinkIntegral (pwR)
open CubeMono (I I_cg I_c I_ad)
open PushProd (ww px)

section
variable {R : Type} (K : DetChain.CRing R)

/-! ## points and values -/

/-- n variables as nested pairs -/
def Vc (R : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => R × Vc R n

/-- the coordinate i -/
def co : ∀ n, Vc R n → Nat → R
  | 0, _, _ => K.zero
  | _ + 1, x, 0 => x.1
  | n + 1, x, i + 1 => co n x.2 i

/-- the point with the coordinates f 0, f 1, … -/
def mk : ∀ n, (Nat → R) → Vc R n
  | 0, _ => ()
  | n + 1, f => (f 0, mk n (fun i => f (i + 1)))

theorem co_mk : ∀ n (f : Nat → R) i, i < n → co K n (mk n f) i = f i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, i + 1, h => co_mk n (fun i => f (i + 1)) i (Nat.lt_of_succ_lt_succ h)

/-- the value of a monomial in the variables k, k + 1, … -/
def em (y : Nat → R) : Nat → List Nat → R
  | _, [] => K.one
  | k, a :: α => K.mul (pwR K (y k) a) (em y (k + 1) α)

/-- the value of a polynomial -/
def ep (y : Nat → R) : List (Term R) → R
  | [] => K.zero
  | t :: p => K.add (K.mul t.1 (em K y 0 t.2)) (ep y p)

theorem em_cg (y z : Nat → R) : ∀ (α : List Nat) k, (∀ i, i < α.length → y (k + i) = z (k + i)) → em K y k α = em K z k α
  | [], _, _ => rfl
  | a :: α, k, h => by
    have h0 : y k = z k := h 0 (Nat.succ_pos _)
    show K.mul (pwR K (y k) a) (em K y (k + 1) α) = K.mul (pwR K (z k) a) (em K z (k + 1) α)
    rw [h0, em_cg y z α (k + 1) (fun i hi => by
      have e := h (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact e)]

theorem em_sh (n : Nat) (x : Vc R (n + 1)) : ∀ (α : List Nat) k, em K (co K (n + 1) x) (k + 1) α = em K (co K n x.2) k α
  | [], _ => rfl
  | a :: α, k => by
    show K.mul (pwR K (co K n x.2 k) a) (em K (co K (n + 1) x) (k + 1 + 1) α) = K.mul (pwR K (co K n x.2 k) a) (em K (co K n x.2) (k + 1) α)
    rw [em_sh n x α (k + 1)]

theorem em_add (y : Nat → R) : ∀ (α β : List Nat) k, em K y k (addE α β) = K.mul (em K y k α) (em K y k β)
  | [], β, k => (K.one_mul _).symm
  | a :: α, [], k => by
    show em K y k (a :: α) = K.mul (em K y k (a :: α)) K.one
    rw [K.mul_comm, K.one_mul]
  | a :: α, b :: β, k => by
    show K.mul (pwR K (y k) (a + b)) (em K y (k + 1) (addE α β)) = K.mul (K.mul (pwR K (y k) a) (em K y (k + 1) α)) (K.mul (pwR K (y k) b) (em K y (k + 1) β))
    rw [GKS.pwR_add, em_add y α β (k + 1)]
    lib_ring

theorem em_zero (y : Nat → R) : ∀ n k, em K y k (zerosL n) = K.one
  | 0, _ => rfl
  | n + 1, k => by
    show K.mul K.one (em K y (k + 1) (zerosL n)) = K.one
    rw [em_zero y n (k + 1), K.one_mul]

theorem ep_app (y : Nat → R) (q : List (Term R)) : ∀ p : List (Term R), ep K y (p ++ q) = K.add (ep K y p) (ep K y q)
  | [] => (K.zero_add _).symm
  | t :: p => by
    show K.add _ (ep K y (p ++ q)) = K.add (K.add _ (ep K y p)) (ep K y q)
    rw [ep_app y q p, K.add_assoc]

theorem ep_map (y : Nat → R) (t : Term R) : ∀ B : List (Term R), ep K y (B.map (mulT K t)) = K.mul (K.mul t.1 (em K y 0 t.2)) (ep K y B)
  | [] => by
    show K.zero = K.mul _ K.zero
    lib_ring
  | s :: B => by
    show K.add (K.mul (K.mul t.1 s.1) (em K y 0 (addE t.2 s.2))) (ep K y (B.map (mulT K t))) = K.mul _ (K.add (K.mul s.1 (em K y 0 s.2)) (ep K y B))
    rw [em_add, ep_map y t B]
    lib_ring

/-- **the value is multiplicative** -/
theorem ep_mul (y : Nat → R) (B : List (Term R)) : ∀ A : List (Term R), ep K y (mulP K A B) = K.mul (ep K y A) (ep K y B)
  | [] => by
    show K.zero = K.mul K.zero _
    lib_ring
  | t :: A => by
    show ep K y (B.map (mulT K t) ++ mulP K A B) = K.mul (K.add (K.mul t.1 (em K y 0 t.2)) (ep K y A)) (ep K y B)
    rw [ep_app, ep_map, ep_mul y B A]
    lib_ring

theorem ep_one (y : Nat → R) (n : Nat) : ep K y (GaussSubst.one K n) = K.one := by
  show K.add (K.mul K.one (em K y 0 (zerosL n))) K.zero = K.one
  rw [em_zero]
  lib_ring

theorem ep_pow (y : Nat → R) (n : Nat) (L : List (Term R)) : ∀ a, ep K y (powP K n L a) = pwR K (ep K y L) a
  | 0 => ep_one K y n
  | a + 1 => by
    show ep K y (mulP K (powP K n L a) L) = K.mul (pwR K (ep K y L) a) (ep K y L)
    rw [ep_mul, ep_pow y n L a]

/-- **the substituted monomial** -/
theorem ep_sub (y : Nat → R) (n : Nat) (O : Nat → Nat → R) : ∀ (α : List Nat) k, ep K y (substM K n O k α) = em K (fun k => ep K y (lin n O k)) k α
  | [], _ => ep_one K y n
  | a :: α, k => by
    show ep K y (mulP K (powP K n (lin n O k) a) (substM K n O (k + 1) α)) = K.mul (pwR K (ep K y (lin n O k)) a) _
    rw [ep_mul, ep_pow, ep_sub y n O α (k + 1)]

/-! ## degrees -/

/-- every term has total degree at most d -/
def Dg (d : Nat) : List (Term R) → Prop
  | [] => True
  | t :: p => sumL t.2 ≤ d ∧ Dg d p

theorem dg_app (d : Nat) (q : List (Term R)) (hq : Dg d q) : ∀ p : List (Term R), Dg d p → Dg d (p ++ q)
  | [], _ => hq
  | _ :: p, h => ⟨h.1, dg_app d q hq p h.2⟩

theorem sum_add : ∀ α β : List Nat, sumL (addE α β) = sumL α + sumL β
  | [], β => (Nat.zero_add _).symm
  | a :: α, [] => rfl
  | a :: α, b :: β => by
    show a + b + sumL (addE α β) = a + sumL α + (b + sumL β)
    rw [sum_add α β]
    lib_nat

theorem dg_map (a b : Nat) (t : Term R) (ht : sumL t.2 ≤ a) : ∀ B : List (Term R), Dg b B → Dg (a + b) (B.map (mulT K t))
  | [], _ => trivial
  | s :: B, h => ⟨by
      show sumL (addE t.2 s.2) ≤ a + b
      rw [sum_add]
      exact Nat.add_le_add ht h.1, dg_map a b t ht B h.2⟩

theorem dg_mul (a b : Nat) (B : List (Term R)) (hB : Dg b B) : ∀ A : List (Term R), Dg a A → Dg (a + b) (mulP K A B)
  | [], _ => trivial
  | t :: A, h => dg_app _ _ (dg_mul a b B hB A h.2) _ (dg_map K a b t h.1 B hB)

theorem sum_zeros : ∀ n, sumL (zerosL n) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + sumL (zerosL n) = 0
    rw [sum_zeros n]

theorem sum_inc : ∀ (i : Nat) (α : List Nat), sumL (incAt i α) ≤ sumL α + 1
  | 0, [] => Nat.le_succ _
  | _ + 1, [] => Nat.le_succ _
  | 0, a :: α => Nat.le_of_eq (show a + 1 + sumL α = a + sumL α + 1 by lib_nat)
  | i + 1, a :: α => Nat.add_le_add_left (sum_inc i α) a

theorem dg_lin (n : Nat) (O : Nat → Nat → R) (k : Nat) : ∀ m, Dg 1 (linF n O k m)
  | 0 => trivial
  | m + 1 => by
    have h := sum_inc m (zerosL n)
    rw [sum_zeros] at h
    have g : Dg 1 [((O k m, unitE n m) : Term R)] := And.intro h trivial
    exact dg_app 1 _ g _ (dg_lin n O k m)

theorem dg_one (n : Nat) : Dg 0 (GaussSubst.one K n) := ⟨Nat.le_of_eq (sum_zeros n), trivial⟩

theorem dg_pow (n : Nat) (L : List (Term R)) (hL : Dg 1 L) : ∀ a, Dg a (powP K n L a)
  | 0 => dg_one K n
  | a + 1 => dg_mul K a 1 L hL _ (dg_pow n L hL a)

theorem dg_sub (n : Nat) (O : Nat → Nat → R) : ∀ (α : List Nat) k, Dg (sumL α) (substM K n O k α)
  | [], _ => dg_one K n
  | a :: α, k => dg_mul K a (sumL α) _ (dg_sub n O α (k + 1)) _ (dg_pow K n _ (dg_lin n O k n) a)

theorem dg_mo (d e : Nat) (h : d ≤ e) : ∀ p : List (Term R), Dg d p → Dg e p
  | [], _ => trivial
  | _ :: p, q => ⟨Nat.le_trans q.1 h, dg_mo d e h p q.2⟩

/-! ## the sums -/

variable (w : R → R) (l : List R) (D : Nat)

/-- the sum over one variable has the Gaussian moments up to the degree D -/
def Eg : Prop := ∀ a, a ≤ D → I K w l (fun x => pwR K x a) = cN K (gm a)

/-- the weight and the points in n variables -/
def wv : ∀ n, Vc R n → R
  | 0 => fun _ => K.one
  | n + 1 => ww K w (wv n)
def lv : ∀ n, List (Vc R n)
  | 0 => [()]
  | n + 1 => px (lv n) l

/-- **the moments** -/
theorem mo_ex (h : Eg K w l D) : ∀ n (α : List Nat), α.length = n → sumL α ≤ D → I K (wv K w n) (lv l n) (fun x => em K (co K n x) 0 α) = cN K (GM α)
  | 0, [], _, _ => by
    show K.add (K.mul K.one K.one) K.zero = K.add K.one K.zero
    rw [K.one_mul]
  | 0, _ :: _, e, _ => Nat.noConfusion e
  | _ + 1, [], e, _ => Nat.noConfusion e
  | n + 1, a :: α, e, hd => by
    have ha : a ≤ D := Nat.le_trans (Nat.le_add_right _ _) hd
    have hb : sumL α ≤ D := Nat.le_trans (Nat.le_add_left _ _) hd
    show I K (ww K w (wv K w n)) (px (lv l n) l) (fun x => em K (co K (n + 1) x) 0 (a :: α)) = cN K (gm a * GM α)
    rw [PushProd.I_pr K w l (wv K w n) (lv l n), SU2CharExp.cN_mul, ← h a ha, ← mo_ex h n α (Nat.succ.inj e) hb, ← PushProd.I_fg K w l (wv K w n) (lv l n)]
    refine I_cg K _ _ _ _ (fun x => I_cg K _ _ _ _ (fun y => ?_))
    show K.mul (pwR K x a) (em K (co K (n + 1) (x, y)) (0 + 1) α) = _
    rw [em_sh K n (x, y) α 0]

theorem I_z {A : Type} (u : A → R) (m : List A) : I K u m (fun _ => K.zero) = K.zero := by
  refine (I_cg K u m _ (fun _ => K.mul K.zero K.zero) (fun _ => by lib_ring)).trans ((I_c K u m K.zero (fun _ => K.zero)).trans ?_)
  generalize I K u m (fun _ => K.zero) = s
  lib_ring

/-- the sum of a polynomial -/
theorem po_ex (h : Eg K w l D) (n : Nat) : ∀ p : List (Term R), LenP n p → Dg D p → I K (wv K w n) (lv l n) (fun x => ep K (co K n x) p) = Gp K p
  | [], _, _ => I_z K _ _
  | t :: p, a, b => by
    show I K (wv K w n) (lv l n) (fun x => K.add (K.mul t.1 (em K (co K n x) 0 t.2)) (ep K (co K n x) p)) = K.add (K.mul t.1 (cN K (GM t.2))) (Gp K p)
    rw [I_ad, I_c, mo_ex K w l D h n t.2 a.1 b.1, po_ex h n p a.2 b.2]

/-- the image of a point under the matrix O -/
def ro (n : Nat) (O : Nat → Nat → R) (x : Vc R n) : Vc R n := mk n (fun k => ep K (co K n x) (lin n O k))

theorem em_ro (n : Nat) (O : Nat → Nat → R) (x : Vc R n) (α : List Nat) (e : α.length = n) :
    em K (co K n (ro K n O x)) 0 α = ep K (co K n x) (substM K n O 0 α) := by
  rw [ep_sub]
  refine em_cg K _ _ α 0 (fun i hi => ?_)
  rw [Nat.zero_add]
  rw [e] at hi
  exact co_mk K n _ i hi

/-- **the invariance under a matrix with orthonormal rows** -/
theorem ro_inv (h : Eg K w l D) (n : Nat) (O : Nat → Nat → R) (hO : Orth K n O) : ∀ p : List (Term R), LenP n p → Dg D p →
    I K (wv K w n) (lv l n) (fun x => ep K (co K n (ro K n O x)) p) = I K (wv K w n) (lv l n) (fun x => ep K (co K n x) p)
  | [], _, _ => rfl
  | t :: p, a, b => by
    show I K (wv K w n) (lv l n) (fun x => K.add (K.mul t.1 (em K (co K n (ro K n O x)) 0 t.2)) (ep K (co K n (ro K n O x)) p)) =
      I K (wv K w n) (lv l n) (fun x => K.add (K.mul t.1 (em K (co K n x) 0 t.2)) (ep K (co K n x) p))
    rw [I_ad, I_ad, I_c, I_c, ro_inv h n O hO p a.2 b.2, mo_ex K w l D h n t.2 a.1 b.1]
    have e : I K (wv K w n) (lv l n) (fun x => em K (co K n (ro K n O x)) 0 t.2) = cN K (GM t.2) := by
      refine (I_cg K _ _ _ _ (fun x => em_ro K n O x t.2 a.1)).trans ?_
      rw [po_ex K w l D h n _ (lenP_substM K n O 0 t.2) (dg_mo _ _ b.1 _ (dg_sub K n O t.2 0))]
      exact rot_inv K n O hO t.2 a.1
    rw [e]

/-- the polynomials of degree at most D -/
def Po (n : Nat) (f : Vc R n → R) : Prop := ∃ p : List (Term R), LenP n p ∧ Dg D p ∧ ∀ x, f x = ep K (co K n x) p

theorem po_inv (h : Eg K w l D) (n : Nat) (O : Nat → Nat → R) (hO : Orth K n O) (f : Vc R n → R) (hf : Po K D n f) :
    I K (wv K w n) (lv l n) f = I K (wv K w n) (lv l n) (fun x => f (ro K n O x)) := by
  obtain ⟨p, a, b, e⟩ := hf
  exact (I_cg K _ _ _ _ e).trans ((ro_inv K w l D h n O hO p a b).symm.trans (I_cg K _ _ _ _ (fun x => (e (ro K n O x)).symm)))
end

/-! ## the loss -/

open LibRat Open.YangMillsC.RatORing CellLoss ModeProd SubLoss

/-- **the condition of ym/SubLoss for a rotation** -/
theorem use_ro (w : Q → Q) (l : List Q) (D : Nat) (h : Eg ratR w l D) (N : Nat) (O : Nat → Nat → Q) (hO : Orth ratR N O) (V : Vc Q N → Vc Q N → Q) (n : Nat)
    (p1 : ∀ k p q, k < n → Po ratR D N (fun z => ratR.mul (V p z) (pow ratR (wv ratR w N) V (lv l N) k z q)))
    (p2 : Po ratR D N (fun p => pow ratR (wv ratR w N) V (lv l N) n p p))
    (p3 : ∀ p, Po ratR D N (fun q => ratR.mul (pow ratR (wv ratR w N) V (lv l N) n p q) (pow ratR (wv ratR w N) V (lv l N) n p q)))
    (p4 : Po ratR D N (fun p => I ratR (wv ratR w N) (lv l N) (fun q => ratR.mul (pow ratR (wv ratR w N) V (lv l N) n p q) (pow ratR (wv ratR w N) V (lv l N) n p q)))) :
    Use (wv ratR w N) (lv l N) V (wv ratR w N) (lv l N) (ro ratR N O) n where
  st := fun k p q hk => po_inv ratR w l D h N O hO _ (p1 k p q hk)
  di := po_inv ratR w l D h N O hO _ p2
  sq := fun p => po_inv ratR w l D h N O hO _ (p3 p)
  so := po_inv ratR w l D h N O hO _ p4

/-- **the loss in rotated coordinates** -/
theorem los_ro (w : Q → Q) (l : List Q) (N : Nat) (O : Nat → Nat → Q) (V : Vc Q N → Vc Q N → Q) (n : Nat)
    (u : Use (wv ratR w N) (lv l N) V (wv ratR w N) (lv l N) (ro ratR N O) n) (R : Q)
    (k : Los (wv ratR w N) (lv l N) (Vs V (ro ratR N O)) n R) : Los (wv ratR w N) (lv l N) V n R := los_sb _ _ _ _ _ _ n u R k

end GaussSub
#print axioms GaussSub.co_mk
#print axioms GaussSub.em_cg
#print axioms GaussSub.em_sh
#print axioms GaussSub.em_add
#print axioms GaussSub.em_zero
#print axioms GaussSub.ep_app
#print axioms GaussSub.ep_map
#print axioms GaussSub.ep_mul
#print axioms GaussSub.ep_one
#print axioms GaussSub.ep_pow
#print axioms GaussSub.ep_sub
#print axioms GaussSub.dg_app
#print axioms GaussSub.sum_add
#print axioms GaussSub.dg_map
#print axioms GaussSub.dg_mul
#print axioms GaussSub.sum_zeros
#print axioms GaussSub.sum_inc
#print axioms GaussSub.dg_lin
#print axioms GaussSub.dg_one
#print axioms GaussSub.dg_pow
#print axioms GaussSub.dg_sub
#print axioms GaussSub.dg_mo
#print axioms GaussSub.mo_ex
#print axioms GaussSub.I_z
#print axioms GaussSub.po_ex
#print axioms GaussSub.em_ro
#print axioms GaussSub.ro_inv
#print axioms GaussSub.po_inv
#print axioms GaussSub.use_ro
#print axioms GaussSub.los_ro
