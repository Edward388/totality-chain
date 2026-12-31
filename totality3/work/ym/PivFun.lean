/-
  ym/PivFun — T45, CL1-b3 (Band0, region of BandP, step 47m-15h): the pivots for forms in functions of a number i < n.
  The vectors of ym/PivAdd are nested pairs; here they come from functions f : Nat → Q, the variable n − 1 first, so "later" means a smaller number.
    tv, sur    every vector comes from a function
    ev_tv      a linear form is Σ_{i < n} b_i f_i;  nr_tv  |x|² is Σ f_i²
    ap_tv      the shift given by a matrix M is **f_i + Σ_{j < i} M_ij f_j**
    ex         the form μ Σ f_i² + Σ_k w_k (Σ_i b_ki f_i)² has pivots
    ratio      **the bound of ym/PivMove.near with every hypothesis stated for functions**: if F_E(f + M f) ≤ F_D(f) + Σ_k w_k ℓ_k(f)² + ε |f|², ℓ_k² ≤ d_k F_D and
               |f|² ≤ ν F_D, then ∏ p_i(E) ≤ ∏_k (1 + w_k d_k) (1 + ε ν)^n ∏ p_i(D)
  With the numbers of the slice of time 0 smallest, M moves the other slices by a multiple of the modes of the slice 0.  The box is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivMove

namespace PivFun

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open PivAdd PivMove

/-- the vector of a function -/
def tv : (n : Nat) → (Nat → Q) → Vc n
  | 0, _ => ()
  | n + 1, f => (f n, tv n f)

theorem tv_ext : ∀ (n : Nat) (f g : Nat → Q), (∀ i, i < n → f i = g i) → tv n f = tv n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show (f n, tv n f) = (g n, tv n g)
    rw [h n (Nat.lt_succ_self n), tv_ext n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- a choice -/
def pk {p : Prop} (a b : Q) : Decidable p → Q
  | isTrue _ => a
  | isFalse _ => b

theorem pk_t {p : Prop} (a b : Q) (h : p) : ∀ d : Decidable p, pk a b d = a
  | isTrue _ => rfl
  | isFalse k => absurd h k

theorem pk_f {p : Prop} (a b : Q) (h : ¬ p) : ∀ d : Decidable p, pk a b d = b
  | isTrue k => absurd k h
  | isFalse _ => rfl

/-- the function of a vector -/
def fe : (n : Nat) → Vc n → Nat → Q
  | 0, _, _ => ratR.zero
  | n + 1, x, i => pk (fe n x.2 i) x.1 (Nat.decLt i n)

theorem fe_lt (n : Nat) (x : Vc (n + 1)) (i : Nat) (h : i < n) : fe (n + 1) x i = fe n x.2 i := pk_t _ _ h _

theorem fe_eq (n : Nat) (x : Vc (n + 1)) : fe (n + 1) x n = x.1 := pk_f _ _ (Nat.lt_irrefl n) _

/-- **every vector comes from a function** -/
theorem sur : ∀ (n : Nat) (x : Vc n), tv n (fe n x) = x
  | 0, _ => rfl
  | n + 1, x => by
    show (fe (n + 1) x n, tv n (fe (n + 1) x)) = x
    rw [fe_eq, tv_ext n _ (fe n x.2) (fun i hi => fe_lt n x i hi), sur n x.2]
    rfl

/-- Σ_{i < n} f i -/
def su : Nat → (Nat → Q) → Q
  | 0, _ => ratR.zero
  | n + 1, f => ratR.add (f n) (su n f)

theorem ev_tv : ∀ (n : Nat) (b f : Nat → Q), ev n (tv n b) (tv n f) = su n (fun i => ratR.mul (b i) (f i))
  | 0, _, _ => rfl
  | n + 1, b, f => congrArg (ratR.add (ratR.mul (b n) (f n))) (ev_tv n b f)

theorem nr_tv : ∀ (n : Nat) (f : Nat → Q), nr n (tv n f) = su n (fun i => ratR.mul (f i) (f i))
  | 0, _ => rfl
  | n + 1, f => congrArg (ratR.add (ratR.mul (f n) (f n))) (nr_tv n f)

/-- the shift of a matrix -/
def ms (M : Nat → Nat → Q) : (n : Nat) → Sh n
  | 0 => ()
  | n + 1 => (tv n (M n), ms M n)

/-- the moved function -/
def mf (M : Nat → Nat → Q) (f : Nat → Q) (i : Nat) : Q := ratR.add (f i) (su i (fun j => ratR.mul (M i j) (f j)))

/-- **the shift in functions** -/
theorem ap_tv (M : Nat → Nat → Q) (f : Nat → Q) : ∀ n, ap n (ms M n) (tv n f) = tv n (mf M f)
  | 0 => rfl
  | n + 1 => by
    show (ratR.add (f n) (ev n (tv n (M n)) (tv n f)), ap n (ms M n) (tv n f)) = (mf M f n, tv n (mf M f))
    rw [ev_tv, ap_tv M f n]
    rfl

/-- the linear forms with their weights and bounds, as vectors -/
def vl (n : Nat) : List ((Nat → Q) × Q × Q) → List (Vc n × Q × Q)
  | [] => []
  | a :: l => (tv n a.1, a.2) :: vl n l

/-- Σ_k w_k ℓ_k(f)² -/
def sf (n : Nat) (f : Nat → Q) : List ((Nat → Q) × Q × Q) → Q
  | [] => ratR.zero
  | a :: l => ratR.add (ratR.mul a.2.1 (ratR.mul (su n (fun i => ratR.mul (a.1 i) (f i))) (su n (fun i => ratR.mul (a.1 i) (f i))))) (sf n f l)

/-- ∏ (1 + w_k d_k) -/
def ff : List ((Nat → Q) × Q × Q) → Q
  | [] => ratR.one
  | a :: l => ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2)) (ff l)

theorem vl_sq (n : Nat) (f : Nat → Q) : ∀ l, sq n (tv n f) (vl n l) = sf n f l
  | [] => rfl
  | a :: l => by
    show ratR.add (ratR.mul a.2.1 (ratR.mul (ev n (tv n a.1) (tv n f)) (ev n (tv n a.1) (tv n f)))) (sq n (tv n f) (vl n l)) = _
    rw [ev_tv, vl_sq n f l]
    rfl

theorem vl_fc (n : Nat) : ∀ l, fc n (vl n l) = ff l
  | [] => rfl
  | a :: l => congrArg (ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2))) (vl_fc n l)

theorem vl_mem (n : Nat) (P : Vc n × Q × Q → Prop) : ∀ l, (∀ a, a ∈ l → P (tv n a.1, a.2)) → ∀ b, b ∈ vl n l → P b
  | [], _, _, h => nomatch h
  | a :: l, k, b, h => by
    cases h with
    | head => exact k a (List.Mem.head _)
    | tail _ h' => exact vl_mem n P l (fun c hc => k c (List.Mem.tail _ hc)) b h'

/-- the squares with weights, as vectors -/
def wl (n : Nat) : List ((Nat → Q) × Q) → List (Vc n × Q)
  | [] => []
  | a :: l => (tv n a.1, a.2) :: wl n l

/-- Σ_k w_k (Σ_i b_ki f_i)² -/
def qs (n : Nat) (f : Nat → Q) : List ((Nat → Q) × Q) → Q
  | [] => ratR.zero
  | a :: l => ratR.add (ratR.mul a.2 (ratR.mul (su n (fun i => ratR.mul (a.1 i) (f i))) (su n (fun i => ratR.mul (a.1 i) (f i))))) (qs n f l)

theorem wl_qf (n : Nat) (f : Nat → Q) : ∀ l, qf n (tv n f) (wl n l) = qs n f l
  | [] => rfl
  | a :: l => by
    show ratR.add (ratR.mul a.2 (ratR.mul (ev n (tv n a.1) (tv n f)) (ev n (tv n a.1) (tv n f)))) (qf n (tv n f) (wl n l)) = _
    rw [ev_tv, wl_qf n f l]
    rfl

theorem wl_mem (n : Nat) : ∀ l : List ((Nat → Q) × Q), (∀ a, a ∈ l → ratO.le ratR.zero a.2) → ∀ b, b ∈ wl n l → ratO.le ratR.zero b.2
  | [], _, _, h => nomatch h
  | a :: l, k, b, h => by
    cases h with
    | head => exact k a (List.Mem.head _)
    | tail _ h' => exact wl_mem n l (fun c hc => k c (List.Mem.tail _ hc)) b h'

/-- D has the values F -/
def Is (n : Nat) (D : PD n) (F : (Nat → Q) → Q) : Prop := ok n D ∧ ∀ f, S n D (tv n f) = F f

/-- **the pivots of a sum of squares exist** -/
theorem ex (n : Nat) (μ : Q) (hμ : Pos ratR ratO μ) (l : List ((Nat → Q) × Q)) (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2) :
    ∃ D : PD n, Is n D (fun f => ratR.add (ratR.mul μ (su n (fun i => ratR.mul (f i) (f i)))) (qs n f l)) := by
  obtain ⟨D, h, e⟩ := PivMove.ex n μ hμ (wl n l) (wl_mem n l hl)
  exact ⟨D, h, fun f => by
    rw [e (tv n f), nr_tv, wl_qf]⟩

/-- **the ratio of the products of the pivots** -/
theorem ratio (n : Nat) (D E : PD n) (FD FE : (Nat → Q) → Q) (hD : Is n D FD) (hE : Is n E FE) (M : Nat → Nat → Q) (l : List ((Nat → Q) × Q × Q))
    (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2 ∧ ∀ f, ratO.le (ratR.mul (su n (fun i => ratR.mul (a.1 i) (f i))) (su n (fun i => ratR.mul (a.1 i) (f i)))) (ratR.mul a.2.2 (FD f)))
    (ε ν : Q) (ε0 : ratO.le ratR.zero ε) (ν0 : ratO.le ratR.zero ν) (hν : ∀ f, ratO.le (su n (fun i => ratR.mul (f i) (f i))) (ratR.mul ν (FD f)))
    (h : ∀ f, ratO.le (FE (mf M f)) (ratR.add (ratR.add (FD f) (sf n f l)) (ratR.mul ε (su n (fun i => ratR.mul (f i) (f i)))))) :
    ratO.le (pd n E) (ratR.mul (ratR.mul (ff l) (PivGau.pc (ratR.add ratR.one (ratR.mul ε ν)) n)) (pd n D)) := by
  rw [← vl_fc n l]
  refine near n D E hD.1 hE.1 (ms M n) (vl n l) (vl_mem n _ l (fun a ha => ?_)) ε ν ε0 ν0 (fun x => ?_) (fun x => ?_)
  · obtain ⟨p, q, r⟩ := hl a ha
    refine ⟨p, q, fun x => ?_⟩
    show ratO.le (ratR.mul (ev n (tv n a.1) x) (ev n (tv n a.1) x)) (ratR.mul a.2.2 (S n D x))
    rw [← sur n x, ev_tv, hD.2]
    exact r _
  · rw [← sur n x, nr_tv, hD.2]
    exact hν _
  · rw [← sur n x, ap_tv, nr_tv, hD.2, hE.2, vl_sq]
    exact h _

end PivFun
#print axioms PivFun.tv_ext
#print axioms PivFun.fe_lt
#print axioms PivFun.fe_eq
#print axioms PivFun.sur
#print axioms PivFun.ev_tv
#print axioms PivFun.nr_tv
#print axioms PivFun.ap_tv
#print axioms PivFun.vl_sq
#print axioms PivFun.vl_fc
#print axioms PivFun.vl_mem
#print axioms PivFun.wl_qf
#print axioms PivFun.wl_mem
#print axioms PivFun.ex
#print axioms PivFun.ratio
#print axioms PivFun.pk_t
#print axioms PivFun.pk_f
