/-
  lib/KernelProd.lean — T46 shared library: a transfer kernel on L uncoupled sites and a decay rate that does not depend
  on L (lib/KernelMix).  States are lists of L site states.
    cfg L        all states;  sum_cfg  their sums are iterated sums
    TL T         the product kernel;  prodf φ fs  the product observable Π (φ f_i)(x_i)
    ks_prod      one step maps Π f_i to Π T f_i;   it_prod  n steps map Π f_i to Π T^n f_i
    sum_prod     Σ over all states of Π f_i = Π Σ f_i
    site         an observable at one site of L + 1:  T_L^n F (x, c) = T^n f (x) (W^n)^L
    unif         T_L^n F (x, c) ≤ T_L^n F (x', c') + V^n M (W^n)^L: the rate V / W is that of one site
    prod_check   spot check
  There is no coupling between the sites; this is the zero-coupling reference case only.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KernelMix

namespace LibKernelProd
open LibSum LibSemi LibKernelMix

/-- All lists a :: c. -/
def ext {X : Type} : List X → List (List X) → List (List X)
  | [], _ => []
  | a :: l, m => m.map (fun c => a :: c) ++ ext l m

/-- All states of L sites. -/
def cfg {X : Type} (l : List X) : Nat → List (List X)
  | 0 => [[]]
  | L + 1 => ext l (cfg l L)

section Semi
variable {R : Type} (K : CSemi R) {X : Type} (l : List X)

theorem sum_extend (F : List X → R) (m : List (List X)) : ∀ l : List X, sum K F (ext l m) = sum K (fun a => sum K (fun c => F (a :: c)) m) l
  | [] => rfl
  | a :: l => by
    show sum K F (m.map (fun c => a :: c) ++ ext l m) = K.add _ _
    rw [sum_append, sum_map, sum_extend F m l]

theorem sum_cfg (F : List X → R) (L : Nat) : sum K F (cfg l (L + 1)) = sum K (fun a => sum K (fun c => F (a :: c)) (cfg l L)) l :=
  sum_extend K F (cfg l L) l

/-- Product kernel. -/
def TL (T : X → X → R) : List X → List X → R
  | [], [] => K.one
  | [], _ :: _ => K.zero
  | _ :: _, [] => K.zero
  | a :: c, b :: d => K.mul (T a b) (TL T c d)

/-- Product observable. -/
def prodf (φ : (X → R) → X → R) : List (X → R) → List X → R
  | [], [] => K.one
  | [], _ :: _ => K.zero
  | _ :: _, [] => K.zero
  | f :: fs, a :: c => K.mul (φ f a) (prodf φ fs c)

theorem sum_z {A : Type} (f : A → R) (h : ∀ a, f a = K.zero) : ∀ l : List A, sum K f l = K.zero
  | [] => rfl
  | a :: l => by show K.add (f a) (sum K f l) = K.zero; rw [h a, sum_z f h l, K.zero_add]

/-- **One step.** -/
theorem ks_prod (T : X → X → R) (φ : (X → R) → X → R) : ∀ (fs : List (X → R)) (c : List X),
    ks K (cfg l fs.length) (TL K T) (prodf K φ fs) c = prodf K (fun f => ks K l T (φ f)) fs c
  | [], [] => by show K.add (K.mul K.one K.one) K.zero = K.one; lib_semi
  | [], _ :: _ => by show K.add (K.mul K.zero K.one) K.zero = K.zero; lib_semi
  | f :: fs, [] => by
    show sum K (fun d => K.mul (TL K T [] d) (prodf K φ (f :: fs) d)) (cfg l (fs.length + 1)) = K.zero
    rw [sum_cfg]
    exact sum_z K _ (fun a => sum_z K _ (fun c => K.zero_mul _) _) _
  | f :: fs, a :: c => by
    show sum K (fun d => K.mul (TL K T (a :: c) d) (prodf K φ (f :: fs) d)) (cfg l (fs.length + 1))
      = K.mul (sum K (fun b => K.mul (T a b) (φ f b)) l) (prodf K (fun f => ks K l T (φ f)) fs c)
    rw [sum_cfg, ← ks_prod T φ fs c, sum_mul]
    refine sum_ext K _ _ (fun b => ?_) l
    show sum K (fun d => K.mul (K.mul (T a b) (TL K T c d)) (K.mul (φ f b) (prodf K φ fs d))) (cfg l fs.length)
      = K.mul (K.mul (T a b) (φ f b)) (sum K (fun d => K.mul (TL K T c d) (prodf K φ fs d)) (cfg l fs.length))
    rw [mul_sum]
    exact sum_ext K _ _ (fun d => by
      generalize TL K T c d = u; generalize prodf K φ fs d = v; generalize T a b = w; generalize φ f b = z; lib_semi) _

/-- **n steps.** -/
theorem it_prod (T : X → X → R) (fs : List (X → R)) : ∀ (n : Nat) (c : List X),
    itk K (cfg l fs.length) (TL K T) (prodf K (fun f => f) fs) n c = prodf K (fun f => itk K l T f n) fs c
  | 0, _ => rfl
  | n + 1, c => (ks_congr K (cfg l fs.length) (TL K T) _ _ (it_prod T fs n) c).trans (ks_prod K l T (fun f => itk K l T f n) fs c)

/-- Products of sums. -/
def prods (φ : (X → R) → X → R) : List (X → R) → R
  | [] => K.one
  | f :: fs => K.mul (sum K (φ f) l) (prods φ fs)

/-- **Sums over all states.** -/
theorem sum_prod (φ : (X → R) → X → R) : ∀ fs : List (X → R), sum K (prodf K φ fs) (cfg l fs.length) = prods K l φ fs
  | [] => by show K.add K.one K.zero = K.one; lib_semi
  | f :: fs => by
    show sum K (prodf K φ (f :: fs)) (cfg l (fs.length + 1)) = K.mul (sum K (φ f) l) (prods K l φ fs)
    rw [sum_cfg, ← sum_prod φ fs, sum_mul]
    exact sum_ext K _ _ (fun a => (mul_sum K (φ f a) (prodf K φ fs) (cfg l fs.length)).symm) l

/-- L copies of the function one. -/
def ones : Nat → List (X → R)
  | 0 => []
  | L + 1 => (fun _ => K.one) :: ones L

theorem ones_len : ∀ L, (ones K (X := X) L).length = L
  | 0 => rfl
  | L + 1 => congrArg (· + 1) (ones_len L)

theorem it_one (T : X → X → R) (W : R) (hW : ∀ x, sum K (T x) l = W) : ∀ n x, itk K l T (fun _ => K.one) n x = pw K W n
  | 0, _ => rfl
  | n + 1, x => by
    show sum K (fun y => K.mul (T x y) (itk K l T (fun _ => K.one) n y)) l = K.mul (pw K W n) W
    rw [sum_ext K _ (fun y => K.mul (T x y) (pw K W n)) (fun y => by rw [it_one T W hW n y]) l, ← sum_mul, hW, K.mul_comm]

theorem prod_ones (T : X → X → R) (W : R) (hW : ∀ x, sum K (T x) l = W) (n : Nat) : ∀ c : List X,
    prodf K (fun f => itk K l T f n) (ones K c.length) c = pw K (pw K W n) c.length
  | [] => rfl
  | a :: c => by
    show K.mul (itk K l T (fun _ => K.one) n a) (prodf K (fun f => itk K l T f n) (ones K c.length) c) = K.mul (pw K (pw K W n) c.length) (pw K W n)
    rw [it_one K l T W hW, prod_ones T W hW n c, K.mul_comm]

/-- The observable f at the first of L + 1 sites. -/
def fst (f : X → R) (L : Nat) : List X → R := prodf K (fun f => f) (f :: ones K L)

/-- **Observables at one site.** -/
theorem site (T : X → X → R) (W : R) (hW : ∀ x, sum K (T x) l = W) (f : X → R) (n : Nat) (x : X) (c : List X) :
    itk K (cfg l (c.length + 1)) (TL K T) (fst K f c.length) n (x :: c) = K.mul (itk K l T f n x) (pw K (pw K W n) c.length) := by
  have h := it_prod K l T (f :: ones K c.length) n (x :: c)
  have e : (f :: ones K (X := X) c.length).length = c.length + 1 := congrArg (· + 1) (ones_len K c.length)
  rw [e] at h
  exact h.trans (congrArg (K.mul _) (prod_ones K l T W hW n c))

end Semi

/-- **A decay rate that does not depend on the number of sites.** -/
theorem unif {X : Type} (l : List X) (T u : X → X → Nat) (q : X → Nat) (W V : Nat)
    (hT : ∀ x y, T x y = q y + u x y) (hW : ∀ x, sum natS (T x) l = W) (hV : ∀ x, sum natS (u x) l ≤ V)
    (f : X → Nat) (M : Nat) (hf : ∀ x, f x ≤ M) (n : Nat) (x x' : X) (c c' : List X) (hc : c.length = c'.length) :
    itk natS (cfg l (c.length + 1)) (TL natS T) (fst natS f c.length) n (x :: c)
      ≤ itk natS (cfg l (c.length + 1)) (TL natS T) (fst natS f c.length) n (x' :: c') + pw natS V n * M * pw natS (pw natS W n) c.length := by
  rw [site natS l T W hW f n x c]
  have e := site natS l T W hW f n x' c'
  rw [← hc] at e
  rw [e]
  refine Nat.le_trans (Nat.mul_le_mul (loss_bd l T u q W V hT hW hV f M hf n x x') (Nat.le_refl _)) (Nat.le_of_eq ?_)
  show (itk natS l T f n x' + pw natS V n * M) * pw natS (pw natS W n) c.length
    = itk natS l T f n x' * pw natS (pw natS W n) c.length + pw natS V n * M * pw natS (pw natS W n) c.length
  generalize itk natS l T f n x' = a; generalize pw natS V n * M = b; generalize pw natS (pw natS W n) c.length = d; lib_nat

/-- **Spot check: three sites with the kernel of rows (3, 1), (1, 3), two steps: 10 · 16 · 16 and 6 · 16 · 16.** -/
theorem prod_check : itk natS (cfg [true, false] 3) (TL natS (fun x y => cond (xor x y) 1 3)) (fst natS (fun y => cond y 1 0) 2) 2 [true, true, false] = 2560 ∧
    itk natS (cfg [true, false] 3) (TL natS (fun x y => cond (xor x y) 1 3)) (fst natS (fun y => cond y 1 0) 2) 2 [false, true, true] = 1536 := by decide

end LibKernelProd

#print axioms LibKernelProd.sum_extend
#print axioms LibKernelProd.sum_cfg
#print axioms LibKernelProd.sum_z
#print axioms LibKernelProd.ks_prod
#print axioms LibKernelProd.it_prod
#print axioms LibKernelProd.sum_prod
#print axioms LibKernelProd.ones_len
#print axioms LibKernelProd.it_one
#print axioms LibKernelProd.prod_ones
#print axioms LibKernelProd.site
#print axioms LibKernelProd.unif
#print axioms LibKernelProd.prod_check
