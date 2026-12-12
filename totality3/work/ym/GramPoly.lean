/-
  ym/GramPoly — T45C-g7c step 4: Gram crossing forms Σ_i c_i g_i · θg_i (θ = the reversal of the link blocks,
  ym/RevBlock) are closed under products, and the crossing plaquette form Σ_v x_v · θx_v and all its truncated
  exponentials Σ_{k<K} c_k (Σ_v x_v θx_v)^k with c_k ≥ 0 are Gram forms; hence
    rp_gram   ∫ F · θF · Gr(L) ≥ 0  for F and the g_i in the lower half and c_i ≥ 0     (HalfRP.gram_half)
  Lean 4 core only, no axioms.
-/
import ym.HalfRP

namespace GramPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI HaarGenS

section
variable (B n : Nat)

/-- the Gram form Σ_i c_i g_i θg_i -/
def grP : List (Q × MP) → MP
  | [] => []
  | (c, g) :: L => mpAdd (mpScale c [] (mpMul g (RevBlock.revP B n g))) (grP L)

/-- its value -/
def grV (ρ : Nat → Q) : List (Q × MP) → Q
  | [] => ratR.zero
  | (c, g) :: L => ratR.add (ratR.mul c (ratR.mul (evP ρ g) (evP (fun v => ρ (RevBlock.rv B n v)) g))) (grV ρ L)

theorem ev_grP (ρ : Nat → Q) : ∀ L : List (Q × MP), evP ρ (grP B n L) = grV B n ρ L
  | [] => rfl
  | (c, g) :: L => by
    show evP ρ (mpAdd _ _) = _
    rw [evP_add, evP_scale, evP_mul, RevBlock.ev_revP, ev_grP ρ L]
    show ratR.add (ratR.mul (ratR.mul c ratR.one) _) _ = _
    rw [show ratR.mul c ratR.one = c by lib_ring]
    all_goals rfl

/-- the products of the entries -/
def mulL (a : Q × MP) (L : List (Q × MP)) : List (Q × MP) := L.map (fun b => (ratR.mul a.1 b.1, mpMul a.2 b.2))

def prodL : List (Q × MP) → List (Q × MP) → List (Q × MP)
  | [], _ => []
  | a :: L1, L2 => mulL a L2 ++ prodL L1 L2

theorem grV_app (ρ : Nat → Q) : ∀ L1 L2 : List (Q × MP), grV B n ρ (L1 ++ L2) = ratR.add (grV B n ρ L1) (grV B n ρ L2)
  | [], L2 => by show grV B n ρ L2 = ratR.add ratR.zero _; lib_ring
  | (c, g) :: L1, L2 => by
    show ratR.add _ (grV B n ρ (L1 ++ L2)) = ratR.add (ratR.add _ (grV B n ρ L1)) _
    rw [grV_app ρ L1 L2]
    generalize grV B n ρ L1 = x
    generalize grV B n ρ L2 = y
    lib_ring

theorem grV_mulL (ρ : Nat → Q) (a : Q × MP) : ∀ L : List (Q × MP),
    grV B n ρ (mulL a L) = ratR.mul (grV B n ρ [a]) (grV B n ρ L)
  | [] => by show ratR.zero = ratR.mul _ ratR.zero; lib_ring
  | (d, g) :: L => by
    show ratR.add (ratR.mul (ratR.mul a.1 d) (ratR.mul (evP ρ (mpMul a.2 g)) (evP (fun v => ρ (RevBlock.rv B n v)) (mpMul a.2 g))))
      (grV B n ρ (mulL a L)) = _
    rw [evP_mul, evP_mul, grV_mulL ρ a L]
    show ratR.add (ratR.mul (ratR.mul a.1 d) (ratR.mul (ratR.mul (evP ρ a.2) (evP ρ g))
        (ratR.mul (evP (fun v => ρ (RevBlock.rv B n v)) a.2) (evP (fun v => ρ (RevBlock.rv B n v)) g))))
      (ratR.mul (ratR.add (ratR.mul a.1 (ratR.mul (evP ρ a.2) (evP (fun v => ρ (RevBlock.rv B n v)) a.2))) ratR.zero)
        (grV B n ρ L)) =
      ratR.mul (ratR.add (ratR.mul a.1 (ratR.mul (evP ρ a.2) (evP (fun v => ρ (RevBlock.rv B n v)) a.2))) ratR.zero)
        (ratR.add (ratR.mul d (ratR.mul (evP ρ g) (evP (fun v => ρ (RevBlock.rv B n v)) g))) (grV B n ρ L))
    generalize evP ρ a.2 = p1
    generalize evP (fun v => ρ (RevBlock.rv B n v)) a.2 = q1
    generalize evP ρ g = p2
    generalize evP (fun v => ρ (RevBlock.rv B n v)) g = q2
    generalize grV B n ρ L = x
    generalize a.1 = c
    lib_ring

/-- **the product of two Gram forms is the Gram form of the products** -/
theorem grV_prod (ρ : Nat → Q) : ∀ L1 L2 : List (Q × MP),
    grV B n ρ (prodL L1 L2) = ratR.mul (grV B n ρ L1) (grV B n ρ L2)
  | [], _ => by show ratR.zero = ratR.mul ratR.zero _; lib_ring
  | a :: L1, L2 => by
    show grV B n ρ (mulL a L2 ++ prodL L1 L2) = _
    rw [grV_app, grV_mulL, grV_prod ρ L1 L2]
    show ratR.add (ratR.mul (ratR.add (ratR.mul a.1 (ratR.mul (evP ρ a.2) (evP (fun v => ρ (RevBlock.rv B n v)) a.2))) ratR.zero)
        (grV B n ρ L2)) (ratR.mul (grV B n ρ L1) (grV B n ρ L2)) =
      ratR.mul (ratR.add (ratR.mul a.1 (ratR.mul (evP ρ a.2) (evP (fun v => ρ (RevBlock.rv B n v)) a.2))) (grV B n ρ L1))
        (grV B n ρ L2)
    generalize ratR.mul a.1 (ratR.mul (evP ρ a.2) (evP (fun v => ρ (RevBlock.rv B n v)) a.2)) = u
    generalize grV B n ρ L1 = x
    generalize grV B n ρ L2 = y
    lib_ring

/-- the linear crossing form Σ_v x_v θx_v -/
def linL (V : List Nat) : List (Q × MP) := V.map (fun v => (oneQ, mpV v))

/-- powers: (Σ_v x_v θx_v)^k -/
def powL (L : List (Q × MP)) : Nat → List (Q × MP)
  | 0 => [(oneQ, mpC oneQ)]
  | k + 1 => prodL L (powL L k)

def powV (x : Q) : Nat → Q
  | 0 => ratR.one
  | k + 1 => ratR.mul x (powV x k)

theorem grV_pow (ρ : Nat → Q) (L : List (Q × MP)) : ∀ k, grV B n ρ (powL L k) = powV (grV B n ρ L) k
  | 0 => by
    show ratR.add (ratR.mul oneQ (ratR.mul (evP ρ (mpC oneQ)) (evP _ (mpC oneQ)))) ratR.zero = ratR.one
    rw [evP_C, evP_C]
    show ratR.add (ratR.mul ratR.one (ratR.mul ratR.one ratR.one)) ratR.zero = ratR.one
    lib_ring
  | k + 1 => by
    show grV B n ρ (prodL L (powL L k)) = _
    rw [grV_prod, grV_pow ρ L k]
    rfl

/-- scaling the coefficients -/
def scL (c : Q) (L : List (Q × MP)) : List (Q × MP) := L.map (fun a => (ratR.mul c a.1, a.2))

theorem grV_sc (ρ : Nat → Q) (c : Q) : ∀ L : List (Q × MP), grV B n ρ (scL c L) = ratR.mul c (grV B n ρ L)
  | [] => by show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | (d, g) :: L => by
    show ratR.add (ratR.mul (ratR.mul c d) _) (grV B n ρ (scL c L)) = _
    rw [grV_sc ρ c L]
    show _ = ratR.mul c (ratR.add (ratR.mul d _) _)
    generalize ratR.mul (evP ρ g) (evP (fun v => ρ (RevBlock.rv B n v)) g) = u
    generalize grV B n ρ L = x
    lib_ring

/-- the truncated exponential Σ_{k<K} c_k (Σ_v x_v θx_v)^k, coefficients listed as cs = [c_0, c_1, …] -/
def expL (L : List (Q × MP)) : Nat → List Q → List (Q × MP)
  | _, [] => []
  | k, c :: cs => scL c (powL L k) ++ expL L (k + 1) cs

end

/-! ## nonnegative coefficients in the lower half -/

def GoodL (bnd : Nat) (L : List (Q × MP)) : Prop := ∀ p, p ∈ L → NN p.1 ∧ MPIdent.VarsLt bnd p.2

theorem good_app {bnd : Nat} : ∀ {L1 L2 : List (Q × MP)}, GoodL bnd L1 → GoodL bnd L2 → GoodL bnd (L1 ++ L2)
  | [], _, _, h2 => h2
  | a :: L1, L2, h1, h2 => fun p hp => by
    cases hp with
    | head => exact h1 a (List.Mem.head _)
    | tail _ hp' => exact good_app (fun q hq => h1 q (List.Mem.tail _ hq)) h2 p hp'

theorem good_map {bnd : Nat} (f : Q × MP → Q × MP) (hf : ∀ a, NN a.1 ∧ MPIdent.VarsLt bnd a.2 → NN (f a).1 ∧ MPIdent.VarsLt bnd (f a).2) :
    ∀ {L : List (Q × MP)}, GoodL bnd L → GoodL bnd (L.map f)
  | [], _ => fun _ hp => nomatch hp
  | a :: L, h => fun p hp => by
    cases hp with
    | head => exact hf a (h a (List.Mem.head _))
    | tail _ hp' => exact good_map f hf (fun q hq => h q (List.Mem.tail _ hq)) p hp'

theorem good_prod {bnd : Nat} : ∀ {L1 L2 : List (Q × MP)}, GoodL bnd L1 → GoodL bnd L2 → GoodL bnd (prodL L1 L2)
  | [], _, _, _ => fun _ hp => nomatch hp
  | a :: L1, L2, h1, h2 => good_app
      (good_map (fun b => (ratR.mul a.1 b.1, mpMul a.2 b.2)) (fun b hb => ⟨TraceRP.posQ.nn_mul _ _ (h1 a (List.Mem.head _)).1 hb.1,
        MPIdent.vl_mul hb.2 (h1 a (List.Mem.head _)).2⟩) h2)
      (good_prod (fun q hq => h1 q (List.Mem.tail _ hq)) h2)

theorem nn_one : NN oneQ := ⟨1, rfl⟩

theorem good_pow {bnd : Nat} (L : List (Q × MP)) (hL : GoodL bnd L) : ∀ k, GoodL bnd (powL L k)
  | 0 => fun p hp => by
    cases hp with
    | head => exact ⟨nn_one, MPIdent.vl_C bnd oneQ⟩
    | tail _ h => nomatch h
  | k + 1 => good_prod hL (good_pow L hL k)

theorem good_exp {bnd : Nat} (L : List (Q × MP)) (hL : GoodL bnd L) : ∀ (k : Nat) (cs : List Q), (∀ c, c ∈ cs → NN c) →
    GoodL bnd (expL L k cs)
  | _, [], _ => fun _ hp => nomatch hp
  | k, c :: cs, hc => good_app
      (good_map (fun a => (ratR.mul c a.1, a.2)) (fun a ha => ⟨TraceRP.posQ.nn_mul _ _ (hc c (List.Mem.head _)) ha.1, ha.2⟩) (good_pow L hL k))
      (good_exp L hL (k + 1) cs (fun d hd => hc d (List.Mem.tail _ hd)))

theorem good_lin (bnd : Nat) : ∀ V : List Nat, (∀ v, v ∈ V → v < bnd) → GoodL bnd (linL V)
  | [], _ => fun _ hp => nomatch hp
  | v :: V, hV => fun p hp => by
    cases hp with
    | head => exact ⟨nn_one, fun t ht w hw => by
        cases ht with
        | head => cases hw with
          | head => exact hV v (List.Mem.head _)
          | tail _ h => nomatch h
        | tail _ h => nomatch h⟩
    | tail _ hp' => exact good_lin bnd V (fun w hw => hV w (List.Mem.tail _ hw)) p hp'

/-! ## reflection positivity with a Gram weight -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem gramH_eq (k : Nat) (F : MP) (ρ : Nat → Q) : ∀ L : List (Q × MP),
    evP ρ (HalfRP.gramH G k F L) =
      ratR.mul (ratR.mul (evP ρ F) (evP (fun v => ρ (RevBlock.rv (2 * G.N * G.N) (k + k) v)) F))
        (grV (2 * G.N * G.N) (k + k) ρ L)
  | [] => by show ratR.zero = ratR.mul _ ratR.zero; lib_ring
  | (c, g) :: L => by
    show evP ρ (mpAdd _ _) = _
    rw [evP_add, evP_scale, evP_mul, evP_mul, RevBlock.ev_revP, evP_mul, gramH_eq k F ρ L]
    show _ = ratR.mul _ (ratR.add (ratR.mul c (ratR.mul (evP ρ g) (evP (fun v => ρ (RevBlock.rv (2 * G.N * G.N) (k + k) v)) g))) _)
    generalize evP ρ F = p1
    generalize evP (fun v => ρ (RevBlock.rv (2 * G.N * G.N) (k + k) v)) F = q1
    generalize evP ρ g = p2
    generalize evP (fun v => ρ (RevBlock.rv (2 * G.N * G.N) (k + k) v)) g = q2
    generalize grV (2 * G.N * G.N) (k + k) ρ L = x
    show ratR.add (ratR.mul (ratR.mul c ratR.one) (ratR.mul (ratR.mul p1 p2) (ratR.mul q1 q2))) (ratR.mul _ x) = _
    lib_ring

include hh in
/-- **reflection positivity with a Gram crossing weight: ∫ F · θF · Σ c_i g_i θg_i ≥ 0** -/
theorem rp_gram (k : Nat) (F : MP) (hF : MPIdent.VarsLt (k * (2 * G.N * G.N)) F) (L : List (Q × MP))
    (hL : GoodL (k * (2 * G.N * G.N)) L) :
    NN (integN G h (k + k) (mpMul (mpMul F (RevBlock.revP (2 * G.N * G.N) (k + k) F)) (grP (2 * G.N * G.N) (k + k) L))) := by
  have e : PEq (mpMul (mpMul F (RevBlock.revP (2 * G.N * G.N) (k + k) F)) (grP (2 * G.N * G.N) (k + k) L))
      (HalfRP.gramH G k F L) := fun ρ => by
    rw [gramH_eq, evP_mul, evP_mul, RevBlock.ev_revP, ev_grP]
    rfl
  rw [integN_peq G h hh (k + k) _ _ e]
  exact HalfRP.gram_half G h hh k F hF L hL

end

end GramPoly

#print axioms GramPoly.ev_grP
#print axioms GramPoly.grV_prod
#print axioms GramPoly.grV_pow
#print axioms GramPoly.grV_sc
#print axioms GramPoly.good_prod
#print axioms GramPoly.good_exp
#print axioms GramPoly.good_lin
#print axioms GramPoly.gramH_eq
#print axioms GramPoly.rp_gram
