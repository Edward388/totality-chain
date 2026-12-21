/-
  lib/acc/AccNWAssemble.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: assembling the
  Nisan–Wigderson reconstruction. If the j-th generator bit, as a function g of the input y, is h applied to the
  values of y at fewer than k positions vs (the agreement points, AccNWFq), the lookup formula lkA a (tbl h a) vs
  computes it with ≤ 5·2^(k−1) gates; and when every substituted formula σ j computes the value v j, the
  reconstruction formula evaluates as the predictor on D at v (assignment congruence, no funext).
    ev_congr/all_congr/any_congr/cnt_congr    evA depends only on the values of the assignment (mutual)
    lk_sigma_ev, lk_sigma_sz                  the lookup formula for a bit that depends on few positions
    recon_val                                 (∀ j, evA x (σ j) = v j) ⇒ evA x (predF c (subA σ D)) = pred of evA v D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWFq

namespace LibAccNWAssemble
open Found.Pnp815 LibAccAFSubst LibAccAFTable LibAccPrgTable LibAccNWRecon

mutual
theorem ev_congr (x y : Nat → Bool) (h : ∀ i, x i = y i) : ∀ f : AF, evA x f = evA y f
  | .var i => h i
  | .neg f => by show (!evA x f) = !evA y f; rw [ev_congr x y h f]
  | .andG l => all_congr x y h l
  | .orG l => any_congr x y h l
  | .modG m l => by
    show (match cntM x m l with | 0 => false | _ + 1 => true) = (match cntM y m l with | 0 => false | _ + 1 => true)
    rw [cnt_congr x y h m l]
theorem all_congr (x y : Nat → Bool) (h : ∀ i, x i = y i) : ∀ l : AFL, allA x l = allA y l
  | .nil => rfl
  | .cons f l => by show (evA x f && allA x l) = (evA y f && allA y l); rw [ev_congr x y h f, all_congr x y h l]
theorem any_congr (x y : Nat → Bool) (h : ∀ i, x i = y i) : ∀ l : AFL, anyA x l = anyA y l
  | .nil => rfl
  | .cons f l => by show (evA x f || anyA x l) = (evA y f || anyA y l); rw [ev_congr x y h f, any_congr x y h l]
theorem cnt_congr (x y : Nat → Bool) (h : ∀ i, x i = y i) (m : Nat) : ∀ l : AFL, cntM x m l = cntM y m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
      (match evA y f with | true => wrapM m (cntM y m l + 1) | false => cntM y m l)
    rw [ev_congr x y h f, cnt_congr x y h m l]
end

/-- **A bit that depends on few positions is a small lookup formula.** -/
theorem lk_sigma_ev (x : Nat → Bool) (a : Nat) (vs : List Nat) (hv : vs.length = a) (h : List Bool → Bool) :
    evA x (lkA a (tbl h a) vs) = h (valsN x vs) := by
  rw [ev_lkA x a _ vs hv]
  exact look_tbl a h _ ((len_valsN x vs).trans hv)

theorem lk_sigma_sz (k a : Nat) (ha : a + 1 ≤ k) (h : List Bool → Bool) (vs : List Nat) :
    szA (lkA a (tbl h a) vs) ≤ 5 * 2 ^ (k - 1) := sub_lk_bound k a ha _ vs

/-- **Value of the reconstruction formula from the values of the pieces.** -/
theorem recon_val (x : Nat → Bool) (c : Bool) (σ : Nat → AF) (D : AF) (v : Nat → Bool)
    (hv : ∀ j, evA x (σ j) = v j) :
    evA x (predF c (subA σ D)) = (match evA v D with | true => c | false => !c) := by
  rw [recon_ev, ev_congr _ v hv D]
  cases evA v D <;> rfl

end LibAccNWAssemble

#print axioms LibAccNWAssemble.ev_congr
#print axioms LibAccNWAssemble.all_congr
#print axioms LibAccNWAssemble.any_congr
#print axioms LibAccNWAssemble.cnt_congr
#print axioms LibAccNWAssemble.lk_sigma_ev
#print axioms LibAccNWAssemble.lk_sigma_sz
#print axioms LibAccNWAssemble.recon_val
