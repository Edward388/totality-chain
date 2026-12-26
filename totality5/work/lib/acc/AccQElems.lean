/-
  lib/acc/AccQElems.lean — T46 shared library (window-5 request TLA9f, step 4): the elements of the quotient ring
  k[y]/(h ++ [1]) of lang/PolQuot as an explicit list. For a field k with a complete duplicate-free list E of its
  elements, the classes of the coefficient vectors of length |h| form a complete duplicate-free list of the quotient
  ring of length |E|^|h| (q_elems).
    pre, vcat, vecs, len_vecs, mem_vecs, mem_len, dist_vecs      all vectors of length n over E
    padTo, len_pad, ext_pad, ext_len_eq                          padding with zeros, coefficient-equal lists
    qv, qv_val, qv_inj, qmap, all_mem, q_elems                    the classes
  Lean 4 core plus lang/PolQuot (copy of agent1's file); proofs by hand, no axioms.
-/
import lang.PolQuot
import lib.KumUnits

namespace LibAccQElems
open DetChain LibRing LibKumUnits
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl trim)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open ResEuclid (FieldT)
open PolQuot (Gm red red_len red_short red_red QT qred)

section
variable {R : Type}

/-- c :: v for every v in V. -/
def pre (c : R) : List (List R) → List (List R)
  | [] => []
  | v :: V => (c :: v) :: pre c V

/-- c :: v for every c in E and v in V. -/
def vcat (V : List (List R)) : List R → List (List R)
  | [] => []
  | c :: E => app (pre c V) (vcat V E)

/-- the vectors of length n with entries in E. -/
def vecs (E : List R) : Nat → List (List R)
  | 0 => [[]]
  | n + 1 => vcat (vecs E n) E

theorem len_pre (c : R) : ∀ V : List (List R), len (pre c V) = len V
  | [] => rfl
  | _ :: V => congrArg (· + 1) (len_pre c V)

theorem len_vcat (V : List (List R)) : ∀ E : List R, len (vcat V E) = len V * len E
  | [] => rfl
  | c :: E => by
    show len (app (pre c V) (vcat V E)) = len V * (len E + 1)
    rw [len_app, len_pre, len_vcat V E]
    generalize len V = a; generalize len E = b
    show a + a * b = a * b + a
    exact Nat.add_comm a (a * b)

theorem len_vecs (E : List R) : ∀ n, len (vecs E n) = len E ^ n
  | 0 => rfl
  | n + 1 => by
    show len (vcat (vecs E n) E) = len E ^ n * len E
    rw [len_vcat, len_vecs E n]

theorem mem_pre (c : R) {v : List R} : ∀ {V : List (List R)}, v ∈ V → c :: v ∈ pre c V
  | [], h => absurd h List.not_mem_nil
  | w :: V, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_pre c h')

theorem mem_pre_inv (c : R) {w : List R} : ∀ {V : List (List R)}, w ∈ pre c V → ∃ v, v ∈ V ∧ w = c :: v
  | [], h => absurd h List.not_mem_nil
  | v :: V, h => by
    cases h with
    | head => exact ⟨v, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := mem_pre_inv c h'
      exact ⟨u, List.Mem.tail _ hu, e⟩

theorem mem_vcat (V : List (List R)) {c : R} {v : List R} (hv : v ∈ V) : ∀ {E : List R}, c ∈ E → c :: v ∈ vcat V E
  | [], h => absurd h List.not_mem_nil
  | d :: E, h => by
    cases h with
    | head => exact mem_app_l _ (mem_pre c hv)
    | tail _ h' => exact mem_app_r _ (mem_vcat V hv h')

theorem mem_vcat_inv (V : List (List R)) {w : List R} : ∀ {E : List R}, w ∈ vcat V E →
    ∃ c v, c ∈ E ∧ v ∈ V ∧ w = c :: v
  | [], h => absurd h List.not_mem_nil
  | d :: E, h => by
    cases mem_app_inv h with
    | inl h1 =>
      obtain ⟨v, hv, e⟩ := mem_pre_inv d h1
      exact ⟨d, v, List.Mem.head _, hv, e⟩
    | inr h1 =>
      obtain ⟨c, v, hc, hv, e⟩ := mem_vcat_inv V h1
      exact ⟨c, v, List.Mem.tail _ hc, hv, e⟩

theorem mem_vecs (E : List R) (hE : ∀ x, x ∈ E) : ∀ v : List R, v ∈ vecs E v.length
  | [] => List.Mem.head _
  | c :: v => mem_vcat (vecs E v.length) (mem_vecs E hE v) (hE c)

theorem mem_len (E : List R) : ∀ n v, v ∈ vecs E n → v.length = n
  | 0, v, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact absurd h' List.not_mem_nil
  | n + 1, w, h => by
    obtain ⟨c, v, _, hv, e⟩ := mem_vcat_inv (vecs E n) h
    rw [e]; exact congrArg Nat.succ (mem_len E n v hv)

theorem dist_pre (c : R) : ∀ {V : List (List R)}, LibPoly.Dist V → LibPoly.Dist (pre c V)
  | [], _ => trivial
  | v :: V, hD => by
    refine ⟨fun b hb e => ?_, dist_pre c hD.2⟩
    obtain ⟨u, hu, eu⟩ := mem_pre_inv c hb
    have : u = v := List.cons.inj (eu.symm.trans e) |>.2
    exact hD.1 u hu this

theorem dist_vcat (V : List (List R)) (hV : LibPoly.Dist V) : ∀ {E : List R}, LibPoly.Dist E → LibPoly.Dist (vcat V E)
  | [], _ => trivial
  | c :: E, hE => dist_app (dist_pre c hV) (dist_vcat V hV hE.2) (fun x h1 h2 => by
      obtain ⟨u, _, e1⟩ := mem_pre_inv c h1
      obtain ⟨d, v, hd, _, e2⟩ := mem_vcat_inv V h2
      have : d = c := (List.cons.inj (e2.symm.trans e1)).1
      exact hE.1 d hd this)

theorem dist_vecs (E : List R) (hE : LibPoly.Dist E) : ∀ n, LibPoly.Dist (vecs E n)
  | 0 => ⟨fun _ h => absurd h List.not_mem_nil, trivial⟩
  | n + 1 => dist_vcat (vecs E n) (dist_vecs E hE n) hE
end

section
variable {R : Type} (K : CRing R)

/-- l padded with z up to length n. -/
def padTo (z : R) : Nat → List R → List R
  | 0, _ => []
  | n + 1, [] => z :: padTo z n []
  | n + 1, a :: l => a :: padTo z n l

theorem len_pad (z : R) : ∀ n l, (padTo z n l).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (len_pad z n [])
  | n + 1, _ :: l => congrArg Nat.succ (len_pad z n l)

theorem coef_nil (i : Nat) : coef K ([] : List R) i = K.zero := by cases i <;> rfl

theorem ext_pad : ∀ n (l : List R), l.length ≤ n → Ext K (padTo K.zero n l) l
  | 0, [], _ => fun _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, [], _ => fun i => by
    cases i with
    | zero => rfl
    | succ i =>
      show coef K (padTo K.zero n []) i = coef K [] (i + 1)
      rw [ext_pad n [] (Nat.zero_le _) i, coef_nil, coef_nil]
  | n + 1, a :: l, h => fun i => by
    cases i with
    | zero => rfl
    | succ i =>
      show coef K (padTo K.zero n l) i = coef K l i
      exact ext_pad n l (Nat.le_of_succ_le_succ h) i

theorem ext_len_eq : ∀ v w : List R, v.length = w.length → Ext K v w → v = w
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: v, b :: w, h, e => by
    have h0 : a = b := e 0
    have h1 : v = w := ext_len_eq v w (Nat.succ.inj h) (fun i => e (i + 1))
    rw [h0, h1]

variable (F : FieldT K) (h : List R)

/-- the class of a coefficient vector. -/
def qv (v : List R) : QT K F h := qred K F h (mk K F.Z v)

theorem qv_val (v : List R) (hv : v.length ≤ h.length) : (qv K F h v).1 = mk K F.Z v :=
  red_short K F h _ (Nat.le_trans (PolQuot.len_trim F.Z.isZ v) hv)

theorem qv_inj (v w : List R) (hv : v.length = h.length) (hw : w.length = h.length) (e : qv K F h v = qv K F h w) :
    v = w := by
  have e1 : mk K F.Z v = mk K F.Z w := by
    rw [← qv_val K F h v (Nat.le_of_eq hv), ← qv_val K F h w (Nat.le_of_eq hw), e]
  have e2 : Ext K v w := ext_trans K _ _ _ (ext_symm K _ _ (ext_mk K F.Z v))
    (ext_trans K _ _ _ (fun i => congrArg (fun p : PolT K F.Z => coef K p.1 i) e1) (ext_mk K F.Z w))
  exact ext_len_eq K v w (hv.trans hw.symm) e2

/-- the classes of a list of vectors. -/
def qmap : List (List R) → List (QT K F h)
  | [] => []
  | v :: V => qv K F h v :: qmap V

theorem len_qmap : ∀ V : List (List R), len (qmap K F h V) = len V
  | [] => rfl
  | _ :: V => congrArg (· + 1) (len_qmap V)

theorem mem_qmap {v : List R} : ∀ {V : List (List R)}, v ∈ V → qv K F h v ∈ qmap K F h V
  | [], hv => absurd hv List.not_mem_nil
  | w :: V, hv => by
    cases hv with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_qmap h')

theorem mem_qmap_inv {x : QT K F h} : ∀ {V : List (List R)}, x ∈ qmap K F h V → ∃ v, v ∈ V ∧ x = qv K F h v
  | [], hx => absurd hx List.not_mem_nil
  | v :: V, hx => by
    cases hx with
    | head => exact ⟨v, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := mem_qmap_inv h'
      exact ⟨u, List.Mem.tail _ hu, e⟩

theorem dist_qmap : ∀ {V : List (List R)}, (∀ v, v ∈ V → v.length = h.length) → LibPoly.Dist V →
    LibPoly.Dist (qmap K F h V)
  | [], _, _ => trivial
  | v :: V, hl, hD => by
    refine ⟨fun b hb e => ?_, dist_qmap (fun u hu => hl u (List.Mem.tail _ hu)) hD.2⟩
    obtain ⟨u, hu, eu⟩ := mem_qmap_inv K F h hb
    have : u = v := qv_inj K F h u v (hl u (List.Mem.tail _ hu)) (hl v (List.Mem.head _)) (eu.symm.trans e)
    exact hD.1 u hu this

theorem all_mem (E : List R) (hE : ∀ x, x ∈ E) (x : QT K F h) : x ∈ qmap K F h (vecs E h.length) := by
  have hx : x.1.1.length ≤ h.length := by
    have e : (red K F h x.1).1.length = x.1.1.length := congrArg (fun p : PolT K F.Z => p.1.length) x.2
    rw [← e]; exact red_len K F h x.1
  have hv : padTo K.zero h.length x.1.1 ∈ vecs E h.length := by
    have hm := mem_vecs E hE (padTo K.zero h.length x.1.1)
    rw [len_pad] at hm; exact hm
  have he : qv K F h (padTo K.zero h.length x.1.1) = x := by
    show qred K F h (mk K F.Z (padTo K.zero h.length x.1.1)) = x
    rw [mk_eq K F.Z _ _ (ext_pad K h.length x.1.1 hx), mk_val]
    exact Subtype.ext x.2
  rw [← he]; exact mem_qmap K F h hv

/-- **The elements of k[y]/(h ++ [1])**: a complete duplicate-free list of length |E|^|h|. -/
theorem q_elems (E : List R) (hE : ∀ x, x ∈ E) (hD : LibPoly.Dist E) :
    (∀ x, x ∈ qmap K F h (vecs E h.length)) ∧ LibPoly.Dist (qmap K F h (vecs E h.length)) ∧
    len (qmap K F h (vecs E h.length)) = len E ^ h.length :=
  ⟨all_mem K F h E hE, dist_qmap K F h (fun v hv => mem_len E _ v hv) (dist_vecs E hD _),
    (len_qmap K F h _).trans (len_vecs E _)⟩
end

end LibAccQElems

#print axioms LibAccQElems.q_elems
#print axioms LibAccQElems.len_pre
#print axioms LibAccQElems.len_vcat
#print axioms LibAccQElems.len_vecs
#print axioms LibAccQElems.mem_pre
#print axioms LibAccQElems.mem_pre_inv
#print axioms LibAccQElems.mem_vcat
#print axioms LibAccQElems.mem_vcat_inv
#print axioms LibAccQElems.mem_vecs
#print axioms LibAccQElems.mem_len
#print axioms LibAccQElems.dist_pre
#print axioms LibAccQElems.dist_vcat
#print axioms LibAccQElems.dist_vecs
#print axioms LibAccQElems.len_pad
#print axioms LibAccQElems.coef_nil
#print axioms LibAccQElems.ext_pad
#print axioms LibAccQElems.ext_len_eq
#print axioms LibAccQElems.qv_val
#print axioms LibAccQElems.qv_inj
#print axioms LibAccQElems.len_qmap
#print axioms LibAccQElems.mem_qmap
#print axioms LibAccQElems.mem_qmap_inv
#print axioms LibAccQElems.dist_qmap
#print axioms LibAccQElems.all_mem
