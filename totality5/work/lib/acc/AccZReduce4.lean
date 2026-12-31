/-
  lib/acc/AccZReduce4.lean — T46 shared library, P vs NP cell 5' (round 1627, piece (c4) of mod3_lower2): the degree
  reduction of Smolensky's argument over F_4. Let p be an F_4 term list of degree <= d (monomials of length n) and K
  with n <= 2K. For every function f there is a term list T of degree <= K + d such that T(x) = f(x) at every 0/1
  point x where p(x) = w^{|x|} (reduce_on4). Write f = sum_U c(U) w^{|U cap x|} (AccZInterp4.interp_z); keep the
  basis element when |U| <= K, and replace it by p times prod_{i notin U} (1 + w x_i) when |U| > K
  (AccZBasis4.zv_flip), which has degree <= d + (n - |U|) <= d + K. Products of term lists: pairsT4 (tv4_pairsT,
  pairsT4_len, pairsT4_deg).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZInterp4
import lib.acc.AccYReduce3
import lib.acc.AccZ6Four

namespace LibAccZReduce4
open LibAccF4 LibAccAnf LibAccAnfGates LibAccAnfOr LibAccAnfMod3 LibAccAnfDeg3 LibAccOrApxPoly3 LibAccYBasis3
  LibAccYReduce3 LibAccZBasis4 LibAccZInterp4

def mapP4 (a : Tm4) : List Tm4 → List Tm4
  | [] => []
  | b :: B => (mul a.1 b.1, orV a.2 b.2) :: mapP4 a B

def pairsT4 (B : List Tm4) : List Tm4 → List Tm4
  | [] => []
  | a :: A => mapP4 a B ++ pairsT4 B A

theorem mul_pair (c d : F4) (l l' : Bool) :
    mul (mul c d) (bf (l && l')) = mul (mul c (bf l)) (mul d (bf l')) := by
  cases c <;> cases d <;> cases l <;> cases l' <;> rfl

theorem tv4_mapP (x : List Bool) (a : Tm4) (ha : a.2.length = x.length) : ∀ B : List Tm4,
    (∀ b, b ∈ B → b.2.length = x.length) → tv4 x (mapP4 a B) = mul (mul a.1 (bf (leL a.2 x))) (tv4 x B)
  | [], _ => (mul_z _).symm
  | b :: B, hB => by
    show add (mul (mul a.1 b.1) (bf (leL (orV a.2 b.2) x))) (tv4 x (mapP4 a B)) =
      mul (mul a.1 (bf (leL a.2 x))) (add (mul b.1 (bf (leL b.2 x))) (tv4 x B))
    rw [tv4_mapP x a ha B (fun b' h' => hB b' (List.Mem.tail b h')), mul_add,
      ← le_or x a.2 b.2 ha (hB b (List.Mem.head B)), mul_pair]

theorem tv4_pairsT (x : List Bool) (B : List Tm4) (hB : ∀ b, b ∈ B → b.2.length = x.length) :
    ∀ A : List Tm4, (∀ a, a ∈ A → a.2.length = x.length) → tv4 x (pairsT4 B A) = mul (tv4 x A) (tv4 x B)
  | [], _ => rfl
  | a :: A, hA => by
    show tv4 x (mapP4 a B ++ pairsT4 B A) = mul (add (mul a.1 (bf (leL a.2 x))) (tv4 x A)) (tv4 x B)
    rw [tv4_app, tv4_mapP x a (hA a (List.Mem.head A)) B hB,
      tv4_pairsT x B hB A (fun a' h' => hA a' (List.Mem.tail a h')), LibAccZ6Four.add_mul']

theorem mapP4_len (n : Nat) (a : Tm4) (ha : a.2.length = n) : ∀ B : List Tm4, (∀ b, b ∈ B → b.2.length = n) →
    ∀ t, t ∈ mapP4 a B → t.2.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: B, hB, t, h => by
    cases h with
    | head => show (orV a.2 b.2).length = n; rw [len_orV a.2 b.2 (ha.trans (hB b (List.Mem.head B)).symm)]; exact ha
    | tail _ h' => exact mapP4_len n a ha B (fun b' hb => hB b' (List.Mem.tail b hb)) t h'

theorem pairsT4_len (n : Nat) (B : List Tm4) (hB : ∀ b, b ∈ B → b.2.length = n) : ∀ A : List Tm4,
    (∀ a, a ∈ A → a.2.length = n) → ∀ t, t ∈ pairsT4 B A → t.2.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: A, hA, t, h => by
    cases mem4_app_inv t _ _ h with
    | inl h1 => exact mapP4_len n a (hA a (List.Mem.head A)) B hB t h1
    | inr h1 => exact pairsT4_len n B hB A (fun a' h' => hA a' (List.Mem.tail a h')) t h1

theorem mapP4_deg (d e : Nat) (a : Tm4) (ha : ones a.2 ≤ d) : ∀ B : List Tm4, (∀ b, b ∈ B → ones b.2 ≤ e) →
    ∀ t, t ∈ mapP4 a B → ones t.2 ≤ d + e
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: B, hB, t, h => by
    cases h with
    | head => exact Nat.le_trans (ones_orV a.2 b.2) (Nat.add_le_add ha (hB b (List.Mem.head B)))
    | tail _ h' => exact mapP4_deg d e a ha B (fun b' hb => hB b' (List.Mem.tail b hb)) t h'

theorem pairsT4_deg (d e : Nat) (B : List Tm4) (hB : ∀ b, b ∈ B → ones b.2 ≤ e) : ∀ A : List Tm4,
    (∀ a, a ∈ A → ones a.2 ≤ d) → ∀ t, t ∈ pairsT4 B A → ones t.2 ≤ d + e
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: A, hA, t, h => by
    cases mem4_app_inv t _ _ h with
    | inl h1 => exact mapP4_deg d e a (hA a (List.Mem.head A)) B hB t h1
    | inr h1 => exact pairsT4_deg d e B hB A (fun a' h' => hA a' (List.Mem.tail a h')) t h1

theorem sc_mem (a : F4) (Q : List Bool → Prop) : ∀ T : List Tm4, (∀ s, s ∈ T → Q s.2) → ∀ s, s ∈ scT a T → Q s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | u :: T, hT, s, h => by
    cases h with
    | head => exact hT u (List.Mem.head T)
    | tail _ h' => exact sc_mem a Q T (fun v hv => hT v (List.Mem.tail u hv)) s h'

def catU4 (F : List Bool → List Tm4) : List (List Bool) → List Tm4
  | [] => []
  | U :: A => F U ++ catU4 F A

theorem tv_catU4 (x : List Bool) (F : List Bool → List Tm4) : ∀ A : List (List Bool),
    tv4 x (catU4 F A) = sumF (fun U => tv4 x (F U)) A
  | [] => rfl
  | U :: A => by
    show tv4 x (F U ++ catU4 F A) = add (tv4 x (F U)) (sumF (fun U => tv4 x (F U)) A)
    rw [tv4_app, tv_catU4 x F A]

theorem catU4_mem (F : List Bool → List Tm4) (Q : List Bool → Prop) : ∀ A : List (List Bool),
    (∀ U, U ∈ A → ∀ s, s ∈ F U → Q s.2) → ∀ s, s ∈ catU4 F A → Q s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | U :: A, hA, s, h => by
    cases mem4_app_inv s _ _ h with
    | inl h1 => exact hA U (List.Mem.head A) s h1
    | inr h1 => exact catU4_mem F Q A (fun V hV => hA V (List.Mem.tail U hV)) s h1

def pieceB4 (p : List Tm4) (U : List Bool) : Bool → List Tm4
  | true => zP .w2 U
  | false => pairsT4 (zP .w (comp U)) p

def piece4 (K : Nat) (p : List Tm4) (U : List Bool) : List Tm4 := pieceB4 p U (leB (ones U) K)

theorem tv_piece4 (K : Nat) (p : List Tm4) (U x : List Bool) (hp : ∀ s, s ∈ p → s.2.length = x.length)
    (hU : U.length = x.length) (hw : tv4 x p = zv .w2 (full x.length) x) : tv4 x (piece4 K p U) = zv .w2 U x := by
  show tv4 x (pieceB4 p U (leB (ones U) K)) = zv .w2 U x
  cases leB (ones U) K with
  | true => exact tv_zP .w2 U x hU
  | false =>
    show tv4 x (pairsT4 (zP .w (comp U)) p) = zv .w2 U x
    have hc : (comp U).length = x.length := (len_comp U).trans hU
    rw [tv4_pairsT x _ (fun s hs => (zP_len .w (comp U) s hs).trans hc) p hp, hw, tv_zP .w (comp U) x hc,
      zv_flip U x hU]

theorem piece4_len (n K : Nat) (p : List Tm4) (hp : ∀ s, s ∈ p → s.2.length = n) (U : List Bool) (hU : U.length = n) :
    ∀ s, s ∈ piece4 K p U → s.2.length = n := by
  show ∀ s, s ∈ pieceB4 p U (leB (ones U) K) → s.2.length = n
  cases leB (ones U) K with
  | true => exact fun s hs => (zP_len .w2 U s hs).trans hU
  | false => exact pairsT4_len n _ (fun s hs => (zP_len .w (comp U) s hs).trans ((len_comp U).trans hU)) p hp

theorem piece4_deg (n K d : Nat) (hK : n ≤ K + K) (p : List Tm4) (hpd : ∀ s, s ∈ p → ones s.2 ≤ d) (U : List Bool)
    (hU : U.length = n) : ∀ s, s ∈ piece4 K p U → ones s.2 ≤ K + d := by
  show ∀ s, s ∈ pieceB4 p U (leB (ones U) K) → ones s.2 ≤ K + d
  cases hb : leB (ones U) K with
  | true => exact fun s hs => Nat.le_trans (zP_deg .w2 U s hs) (Nat.le_trans (leB_le _ _ hb) (Nat.le_add_right K d))
  | false =>
    have hc := comp_small U K (hU ▸ hK) (leB_gt _ _ hb)
    intro s hs
    have := pairsT4_deg d K _ (fun s hs => Nat.le_trans (zP_deg .w (comp U) s hs) hc) p hpd s hs
    rw [Nat.add_comm d K] at this
    exact this

/-- **degree reduction on the points where p equals w^{|x|}.** -/
theorem reduce_on4 (n K d : Nat) (hK : n ≤ K + K) (p : List Tm4) (hpl : ∀ s, s ∈ p → s.2.length = n)
    (hpd : ∀ s, s ∈ p → ones s.2 ≤ d) (f : List Bool → F4) : Exists fun T : List Tm4 =>
    (∀ s, s ∈ T → s.2.length = n) ∧ (∀ s, s ∈ T → ones s.2 ≤ K + d) ∧
    ∀ x : List Bool, x.length = n → tv4 x p = zv .w2 (full x.length) x → tv4 x T = f x := by
  obtain ⟨c, hc⟩ := interp_z n f
  refine ⟨catU4 (fun U => scT (c U) (piece4 K p U)) (allV n),
    catU4_mem _ (fun m => m.length = n) (allV n) (fun U hU => sc_mem (c U) (fun m => m.length = n) _
      (piece4_len n K p hpl U (len_mem_all n U hU))),
    catU4_mem _ (fun m => ones m ≤ K + d) (allV n) (fun U hU => sc_mem (c U) (fun m => ones m ≤ K + d) _
      (piece4_deg n K d hK p hpd U (len_mem_all n U hU))),
    fun x hx hw => ?_⟩
  rw [tv_catU4, hc x hx]
  unfold sZ
  have g : ∀ A : List (List Bool), (∀ U, U ∈ A → U.length = n) →
      sumF (fun U => tv4 x (scT (c U) (piece4 K p U))) A = sumF (fun U => mul (c U) (zv .w2 U x)) A := by
    intro A
    induction A with
    | nil => intro _; rfl
    | cons U A ih =>
      intro hA
      show add (tv4 x (scT (c U) (piece4 K p U))) _ = add (mul (c U) (zv .w2 U x)) _
      rw [ih (fun V hV => hA V (List.Mem.tail U hV)), tv4_sc,
        tv_piece4 K p U x (fun s hs => (hpl s hs).trans hx.symm) ((hA U (List.Mem.head A)).trans hx.symm) hw]
  exact g (allV n) (fun U hU => len_mem_all n U hU)

end LibAccZReduce4

#print axioms LibAccZReduce4.mul_pair
#print axioms LibAccZReduce4.tv4_mapP
#print axioms LibAccZReduce4.tv4_pairsT
#print axioms LibAccZReduce4.mapP4_len
#print axioms LibAccZReduce4.pairsT4_len
#print axioms LibAccZReduce4.mapP4_deg
#print axioms LibAccZReduce4.pairsT4_deg
#print axioms LibAccZReduce4.sc_mem
#print axioms LibAccZReduce4.tv_catU4
#print axioms LibAccZReduce4.catU4_mem
#print axioms LibAccZReduce4.tv_piece4
#print axioms LibAccZReduce4.piece4_len
#print axioms LibAccZReduce4.piece4_deg
#print axioms LibAccZReduce4.reduce_on4
