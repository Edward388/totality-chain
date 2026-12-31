/-
  lib/acc/AccSmol3.lean — T46 shared library (round 1465): Smolensky's counting bound over F_3. Let p be an F_3
  polynomial of degree <= d (monomials of length n) and K with n <= 2K. If S is a list of pairwise distinct 0/1
  vectors of length n at which p equals parity, then |S| is at most the number of monomials of length n and degree
  <= K + d (smol_count). Values on S are coefficient vectors over those monomials: every function agrees on S with
  a polynomial of degree <= K + d (AccYReduce3.reduce_on), whose terms regroup over the distinct monomial list
  (regroup); then AccPigeon3.surj_dim.
    sel, sumZ_zero, pick, coefT, coefV, zipT, tv_zipT, regroup, mem_allB, dist_allB, monos, mem_monos, dist_monos,
    lookV, valS, valS_look, smol_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYReduce3
import lib.acc.AccAnfCount

namespace LibAccSmol3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfOr LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccAnfCount
  LibAccPigeon3 LibAccYInterp3 LibAccYReduce3

def sel : Bool → Z3 → Z3
  | true, z => z
  | false, _ => .z0

theorem beqL_symm (a b : List Bool) (h : beqL a b = false) : beqL b a = false := by
  cases e : beqL b a with
  | false => rfl
  | true => rw [beqL_eq b a e, beqL_refl] at h; exact Bool.noConfusion h

theorem sumZ_zero (g : List Bool → Z3) : ∀ M : List (List Bool), (∀ m, m ∈ M → g m = .z0) → sumZ g M = .z0
  | [], _ => rfl
  | m :: M, h => by
    show add3 (g m) (sumZ g M) = .z0
    rw [h m (List.Mem.head M), sumZ_zero g M (fun m' hm => h m' (List.Mem.tail m hm))]; rfl

/-- picking out one monomial of a distinct list. -/
theorem pick (s : List Bool) (a : Z3) (g : List Bool → Z3) : ∀ M : List (List Bool), DistG beqL M → s ∈ M →
    sumZ (fun m => mul3 (sel (beqL s m) a) (g m)) M = mul3 a (g s)
  | [], _, h => absurd h List.not_mem_nil
  | m :: M, hD, hs => by
    cases hD with
    | cons hne hM =>
      show add3 (mul3 (sel (beqL s m) a) (g m)) (sumZ (fun m => mul3 (sel (beqL s m) a) (g m)) M) = mul3 a (g s)
      cases hs with
      | head =>
        rw [beqL_refl, sumZ_zero _ M (fun m' hm => by
          show mul3 (sel (beqL s m') a) (g m') = .z0
          rw [beqL_symm m' s (hne m' hm)]; cases g m' <;> rfl)]
        show add3 (mul3 a (g s)) .z0 = mul3 a (g s)
        cases mul3 a (g s) <;> rfl
      | tail _ h' =>
        rw [hne s h', pick s a g M hM h']
        show add3 (mul3 .z0 (g m)) (mul3 a (g s)) = mul3 a (g s)
        cases g m <;> cases mul3 a (g s) <;> rfl

def coefT (m : List Bool) : List Tm → Z3
  | [] => .z0
  | s :: T => add3 (sel (beqL s.2 m) s.1) (coefT m T)

def coefV (T : List Tm) : List (List Bool) → List Z3
  | [] => []
  | m :: M => coefT m T :: coefV T M

def zipT : List Z3 → List (List Bool) → List Tm
  | a :: c, m :: M => (a, m) :: zipT c M
  | [], _ => []
  | _ :: _, [] => []

theorem len_coefV (T : List Tm) : ∀ M : List (List Bool), (coefV T M).length = M.length
  | [] => rfl
  | _ :: M => congrArg Nat.succ (len_coefV T M)

theorem tv_zipT (x : List Bool) (T : List Tm) : ∀ M : List (List Bool),
    tv x (zipT (coefV T M) M) = sumZ (fun m => mul3 (coefT m T) (b3 (leL m x))) M
  | [] => rfl
  | m :: M => by
    show add3 (mul3 (coefT m T) (b3 (leL m x))) (tv x (zipT (coefV T M) M)) = _
    rw [tv_zipT x T M]; rfl

/-- **regrouping**: terms over a distinct monomial list containing all their monomials. -/
theorem regroup (x : List Bool) (M : List (List Bool)) (hD : DistG beqL M) : ∀ T : List Tm, (∀ s, s ∈ T → s.2 ∈ M) →
    tv x (zipT (coefV T M) M) = tv x T
  | [], _ => by
    rw [tv_zipT]
    exact sumZ_zero _ M (fun m _ => by cases b3 (leL m x) <;> rfl)
  | s :: T, hT => by
    rw [tv_zipT]
    have ih := regroup x M hD T (fun u hu => hT u (List.Mem.tail s hu))
    rw [tv_zipT] at ih
    show sumZ (fun m => mul3 (add3 (sel (beqL s.2 m) s.1) (coefT m T)) (b3 (leL m x))) M =
      add3 (mul3 s.1 (b3 (leL s.2 x))) (tv x T)
    rw [sumZ_congr _ (fun m => add3 (mul3 (sel (beqL s.2 m) s.1) (b3 (leL m x))) (mul3 (coefT m T) (b3 (leL m x))))
      (fun m => by cases sel (beqL s.2 m) s.1 <;> cases coefT m T <;> cases b3 (leL m x) <;> rfl) M,
      sumZ_add, pick s.2 s.1 (fun m => b3 (leL m x)) M hD (hT s (List.Mem.head T)), ih]

theorem memF_cons (h : Bool) (v : List Bool) : ∀ A : List (List Bool), v ∈ A → (h :: v) ∈ mapF (List.cons h) A
  | [], hv => absurd hv List.not_mem_nil
  | u :: A, hv => by
    cases hv with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (memF_cons h v A h')

theorem memB_app_l (v : List Bool) : ∀ A B : List (List Bool), v ∈ A → v ∈ A ++ B
  | [], _, h => absurd h List.not_mem_nil
  | a :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (memB_app_l v A B h')

theorem memB_app_r (v : List Bool) : ∀ A B : List (List Bool), v ∈ B → v ∈ A ++ B
  | [], _, h => h
  | a :: A, B, h => List.Mem.tail a (memB_app_r v A B h)

theorem memB_app_inv (v : List Bool) : ∀ A B : List (List Bool), v ∈ A ++ B → v ∈ A ∨ v ∈ B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ h' =>
      cases memB_app_inv v A B h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h1 => exact Or.inr h1

theorem mem_allB : ∀ v : List Bool, v ∈ allV v.length
  | [] => List.Mem.head _
  | false :: v => memB_app_l _ _ _ (memF_cons false v _ (mem_allB v))
  | true :: v => memB_app_r _ _ _ (memF_cons true v _ (mem_allB v))

theorem memF_inv (h : Bool) (v : List Bool) : ∀ A : List (List Bool), v ∈ mapF (List.cons h) A →
    Exists fun u => u ∈ A ∧ v = h :: u
  | [], hv => absurd hv List.not_mem_nil
  | u :: A, hv => by
    cases hv with
    | head => exact ⟨u, List.Mem.head A, rfl⟩
    | tail _ h' =>
      obtain ⟨w, hw, e⟩ := memF_inv h v A h'
      exact ⟨w, List.Mem.tail u hw, e⟩

theorem beqL_cons_same (b : Bool) (u w : List Bool) : beqL (b :: u) (b :: w) = beqL u w := by
  cases b <;> rfl

theorem dist_mapF (h : Bool) : ∀ A : List (List Bool), DistG beqL A → DistG beqL (mapF (List.cons h) A)
  | [], _ => DistG.nil
  | u :: A, hD => by
    cases hD with
    | cons hne hA =>
      refine DistG.cons (fun t ht => ?_) (dist_mapF h A hA)
      obtain ⟨w, hw, e⟩ := memF_inv h t A ht
      rw [e, beqL_cons_same]; exact hne w hw

theorem dist_appB : ∀ A B : List (List Bool), DistG beqL A → DistG beqL B →
    (∀ a b, a ∈ A → b ∈ B → beqL b a = false) → DistG beqL (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, hA, hB, hx => by
    cases hA with
    | cons hne hA' =>
      refine DistG.cons (fun t ht => ?_) (dist_appB A B hA' hB (fun a' b ha hb => hx a' b (List.Mem.tail a ha) hb))
      cases memB_app_inv t A B ht with
      | inl h => exact hne t h
      | inr h => exact hx a t (List.Mem.head A) h

theorem dist_allB : ∀ n, DistG beqL (allV n)
  | 0 => DistG.cons (fun _ h => absurd h List.not_mem_nil) DistG.nil
  | n + 1 => by
    refine dist_appB _ _ (dist_mapF false _ (dist_allB n)) (dist_mapF true _ (dist_allB n)) (fun a b ha hb => ?_)
    obtain ⟨u, _, eu⟩ := memF_inv false a _ ha
    obtain ⟨w, _, ew⟩ := memF_inv true b _ hb
    rw [eu, ew]; rfl

/-- monomials of length n and degree <= D. -/
def filt (D : Nat) : List (List Bool) → List (List Bool)
  | [] => []
  | m :: M => match leB (ones m) D with
    | true => m :: filt D M
    | false => filt D M

def monos (n D : Nat) : List (List Bool) := filt D (allV n)

theorem mem_filt (D : Nat) (m : List Bool) (hm : ones m ≤ D) : ∀ M : List (List Bool), m ∈ M → m ∈ filt D M
  | [], h => absurd h List.not_mem_nil
  | u :: M, h => by
    show m ∈ (match leB (ones u) D with | true => u :: filt D M | false => filt D M)
    cases h with
    | head =>
      cases e : leB (ones m) D with
      | true => exact List.Mem.head _
      | false => exact absurd (leB_gt _ _ e) (Nat.not_lt_of_le hm)
    | tail _ h' =>
      cases leB (ones u) D with
      | true => exact List.Mem.tail u (mem_filt D m hm M h')
      | false => exact mem_filt D m hm M h'

theorem filt_sub (D : Nat) (m : List Bool) : ∀ M : List (List Bool), m ∈ filt D M → m ∈ M
  | [], h => absurd h List.not_mem_nil
  | u :: M, h => by
    revert h
    show m ∈ (match leB (ones u) D with | true => u :: filt D M | false => filt D M) → m ∈ u :: M
    cases leB (ones u) D with
    | true =>
      intro h
      cases h with
      | head => exact List.Mem.head M
      | tail _ h' => exact List.Mem.tail u (filt_sub D m M h')
    | false => intro h; exact List.Mem.tail u (filt_sub D m M h)

theorem dist_filt (D : Nat) : ∀ M : List (List Bool), DistG beqL M → DistG beqL (filt D M)
  | [], _ => DistG.nil
  | u :: M, hD => by
    cases hD with
    | cons hne hM =>
      show DistG beqL (match leB (ones u) D with | true => u :: filt D M | false => filt D M)
      cases leB (ones u) D with
      | true => exact DistG.cons (fun t ht => hne t (filt_sub D t M ht)) (dist_filt D M hM)
      | false => exact dist_filt D M hM

theorem mem_monos (n D : Nat) (m : List Bool) (hl : m.length = n) (hd : ones m ≤ D) : m ∈ monos n D := by
  have h := mem_allB m
  rw [hl] at h
  exact mem_filt D m hd _ h

theorem dist_monos (n D : Nat) : DistG beqL (monos n D) := dist_filt D _ (dist_allB n)

/-- the value of v at the position of x in S. -/
def lookV : List (List Bool) → List Z3 → List Bool → Z3
  | s :: S, a :: v, x => match beqL s x with
    | true => a
    | false => lookV S v x
  | [], _, _ => .z0
  | _ :: _, [], _ => .z0

def valS (g : List Bool → Z3) : List (List Bool) → List Z3
  | [] => []
  | x :: S => g x :: valS g S

theorem len_valS (g : List Bool → Z3) : ∀ S : List (List Bool), (valS g S).length = S.length
  | [] => rfl
  | _ :: S => congrArg Nat.succ (len_valS g S)

theorem valS_congr (g h : List Bool → Z3) : ∀ S : List (List Bool), (∀ x, x ∈ S → g x = h x) → valS g S = valS h S
  | [], _ => rfl
  | x :: S, e => by
    show g x :: valS g S = h x :: valS h S
    rw [e x (List.Mem.head S), valS_congr g h S (fun y hy => e y (List.Mem.tail x hy))]

theorem valS_look : ∀ (S : List (List Bool)) (v : List Z3), DistG beqL S → v.length = S.length → valS (lookV S v) S = v
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | s :: S, a :: v, hD, hl => by
    cases hD with
    | cons hne hS =>
      show (match beqL s s with | true => a | false => lookV S v s) :: valS (lookV (s :: S) (a :: v)) S = a :: v
      rw [beqL_refl]
      have e : valS (lookV (s :: S) (a :: v)) S = valS (lookV S v) S :=
        valS_congr _ _ S (fun x hx => by
          show (match beqL s x with | true => a | false => lookV S v x) = lookV S v x
          rw [beqL_symm x s (hne x hx)])
      rw [e, valS_look S v hS (Nat.succ.inj hl)]

/-- **Smolensky's count**: the points where a degree-d polynomial equals parity are at most the monomials of
degree <= K + d (n <= 2K). -/
theorem smol_count (n K d : Nat) (hK : n ≤ K + K) (p : List Tm) (hpl : ∀ s, s ∈ p → s.2.length = n)
    (hpd : ∀ s, s ∈ p → ones s.2 ≤ d) (S : List (List Bool)) (hS : DistG beqL S) (hSl : ∀ x, x ∈ S → x.length = n)
    (hSp : ∀ x, x ∈ S → tv x p = b3 (parL x)) : S.length ≤ (monos n (K + d)).length := by
  refine surj_dim S.length (monos n (K + d)).length (fun c => valS (fun x => tv x (zipT c (monos n (K + d)))) S)
    (fun v hv => ?_)
  obtain ⟨T, hTl, hTd, hT⟩ := reduce_on n K d hK p hpl hpd (lookV S v)
  refine ⟨coefV T (monos n (K + d)), len_coefV T _, ?_⟩
  show valS (fun x => tv x (zipT (coefV T (monos n (K + d))) (monos n (K + d)))) S = v
  rw [valS_congr _ (lookV S v) S (fun x hx => by
    show tv x (zipT (coefV T (monos n (K + d))) (monos n (K + d))) = lookV S v x
    rw [regroup x _ (dist_monos n (K + d)) T (fun s hs => mem_monos n (K + d) s.2 (hTl s hs) (hTd s hs))]
    exact hT x (hSl x hx) (hSp x hx))]
  exact valS_look S v hS hv

end LibAccSmol3

#print axioms LibAccSmol3.beqL_symm
#print axioms LibAccSmol3.sumZ_zero
#print axioms LibAccSmol3.pick
#print axioms LibAccSmol3.len_coefV
#print axioms LibAccSmol3.tv_zipT
#print axioms LibAccSmol3.regroup
#print axioms LibAccSmol3.memF_cons
#print axioms LibAccSmol3.memB_app_l
#print axioms LibAccSmol3.memB_app_r
#print axioms LibAccSmol3.memB_app_inv
#print axioms LibAccSmol3.mem_allB
#print axioms LibAccSmol3.memF_inv
#print axioms LibAccSmol3.beqL_cons_same
#print axioms LibAccSmol3.dist_mapF
#print axioms LibAccSmol3.dist_appB
#print axioms LibAccSmol3.dist_allB
#print axioms LibAccSmol3.mem_filt
#print axioms LibAccSmol3.filt_sub
#print axioms LibAccSmol3.dist_filt
#print axioms LibAccSmol3.mem_monos
#print axioms LibAccSmol3.dist_monos
#print axioms LibAccSmol3.len_valS
#print axioms LibAccSmol3.valS_congr
#print axioms LibAccSmol3.valS_look
#print axioms LibAccSmol3.smol_count
