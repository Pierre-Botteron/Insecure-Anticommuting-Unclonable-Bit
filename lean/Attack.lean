import Local
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The coherent lift, in branch form. Work in the operator ring of the
ciphertext and all auxiliary registers. Labels are kept as external indices.
A prefix and a suffix contain just the selected gates, in increasing order.
The queried bit between them may be either value. -/
namespace Attack
variable {A : Type*} [Ring A] [StarRing A]

def Iso (a : A) := star a * a = 1

theorem Iso.mul {a b : A} (ha : Iso a) (hb : Iso b) : Iso (a*b) := by
  unfold Iso at *
  rw [star_mul, ← mul_assoc, mul_assoc (star b), ha, mul_one, hb]

-- Two minus signs cancel. This applies both to (Gᵢ,Dᵢ) and to (Gᵢ,Pᵢ)
-- with the latter pair having just one minus sign against another gate.
omit [StarRing A] in
theorem cancel {g d t : A} (hg : g*t = -(t*g)) (hd : d*t = -(t*d)) :
    Commute (g*d) t := by
  show g*d*t = t*(g*d)
  rw [mul_assoc, hd, mul_neg, ← mul_assoc, hg, neg_mul, neg_neg, mul_assoc]

omit [StarRing A] in
theorem one_sign {g p t : A} (hg : g*t = -(t*g)) (hp : Commute p t) :
    (g*p)*t = -(t*(g*p)) := by
  rw [mul_assoc, hp.eq, ← mul_assoc, hg, neg_mul, mul_assoc]

-- T = Gᵢ Pᵢ, B = Gᵢ Dᵢ, N = Charlie's auxiliary observable Nᵢ.
structure Query (A : Type*) [Ring A] [StarRing A] where
  T : A
  B : A
  N : A
  unit : Iso T
  invol : T*T = 1
  bob : Commute B T
  charlie : Commute N T

namespace Query
variable (q : Query A)
structure Other (q : Query A) (t : A) : Prop where
  unit : Iso t
  bob : Commute q.B t
  charlie : Commute q.N t
  cross : q.T*t = -(t*q.T)

def Good (w : List A) := ∀ t ∈ w, q.Other t

theorem products (w : List A) (h : q.Good w) :
    Iso w.prod ∧ Commute q.B w.prod ∧ Commute q.N w.prod := by
  induction w with
  | nil => simp [Iso, Commute, SemiconjBy]
  | cons a w ih =>
    have ha := h a (by simp)
    obtain ⟨hu,hb,hc⟩ := ih (fun t ht => h t (by simp [ht]))
    exact ⟨ha.unit.mul hu,ha.bob.mul_right hb,ha.charlie.mul_right hc⟩

-- The parity (-1)^length is exactly Charlie's product of Z outcomes.
def parity : List A → A → A
  | [], x => x
  | _::w, x => -(parity w x)

theorem crossSuffix (w : List A) (h : q.Good w) :
    w.prod*q.T = parity w (q.T*w.prod) := by
  have move (t x : A) (l : List A) : parity l (t*x) = t * parity l x := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [parity, ih, mul_neg]
  have neg (x : A) (l : List A) : parity l (-x) = -parity l x := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [parity, ih]
  induction w with
  | nil => simp [parity]
  | cons t w ih =>
    have ht := (h t (by simp)).cross
    rw [List.prod_cons, mul_assoc, ih (fun a ha => h a (by simp [ha])),
      parity, ← mul_assoc q.T, ht, neg_mul, neg, neg_neg, mul_assoc, move t]

def bitGate (b : Bool) : A := if b then q.T else 1
def branch (l r : List A) (b : Bool) : A := l.prod * q.bitGate b * r.prod

theorem lift (l r : List A) (b : Bool) (hl : q.Good l) (hr : q.Good r) :
    Iso (q.branch l r b) ∧
    q.B * q.branch l r b = q.branch l r b * q.B ∧
    parity r (q.N * q.branch l r (!b)) = q.branch l r b * (q.T*q.N) := by
  obtain ⟨ul,bl,nl⟩ := q.products l hl
  obtain ⟨ur,br,nr⟩ := q.products r hr
  have ub : Iso (q.bitGate b) := by cases b <;> simp [bitGate,Iso, show star q.T * q.T = 1 from q.unit]
  have bb : Commute q.B (q.bitGate b) := by cases b <;> simp [bitGate,q.bob]
  have nb : Commute q.N (q.bitGate (!b)) := by cases b <;> simp [bitGate,q.charlie]
  have flip : q.bitGate b * q.T = q.bitGate (!b) := by cases b <;> simp [bitGate,q.invol]
  have lr (a x c : A) (w : List A) : parity w (a*x*c) = a*parity w x*c := by
    induction w with
    | nil => rfl
    | cons t w ih => simp only [parity, ih, mul_neg, neg_mul]
  refine ⟨(ul.mul ub).mul ur, ((bl.mul_right bb).mul_right br).eq, ?_⟩
  unfold branch
  rw [((nl.mul_right nb).mul_right nr).eq, ← mul_assoc _ q.T q.N,
      mul_assoc _ r.prod q.T, q.crossSuffix r hr, ← lr,
      ← mul_assoc _ q.T r.prod, mul_assoc l.prod (q.bitGate b) q.T, flip]

def compress (l r : List A) (b : Bool) : A × A × A × A :=
  let v := q.branch l r b
  let c := parity r (q.N * q.branch l r (!b))
  (star v * v, star v * (q.B*v), star v * c, star v * (q.B*c))

theorem compression (l r : List A) (b : Bool) (hl : q.Good l) (hr : q.Good r) :
    q.compress l r b = (1,q.B,q.T*q.N,q.B*(q.T*q.N)) := by
  obtain ⟨hu,hb,hc⟩ := q.lift l r b hl hr
  unfold Iso at hu
  simp only [compress, hc, ← mul_assoc q.B, hb, ← mul_assoc (star _), hu, one_mul]

end Query

-- Real expectations on a product input. These are precisely tensor
-- factorization on the four words used in the score. The numerical
-- contractions on the auxiliary registers are defined and checked in Local.
structure Input (q : Query A) (s : ℝ) (E : A → ℝ) : Prop where
  sign : s*s = 1
  normalized : E 1 = 1
  first : E q.B = s * moment 1
  second : E (q.T*q.N) = s * moment 2
  joint : E (q.B*(q.T*q.N)) = moment 3

noncomputable def score (s : ℝ) (E : A → ℝ) (v : A × A × A × A) : ℝ :=
  (E v.1 + s*E v.2.1 + s*E v.2.2.1 + E v.2.2.2)/4

theorem constant_branch (q : Query A) (l r : List A) (b : Bool)
    (hl : q.Good l) (hr : q.Good r) (s : ℝ) (E : A → ℝ) (h : Input q s E) :
    score s E (q.compress l r b) = 17/32 := by
  rw [q.compression l r b hl hr]
  obtain ⟨d,e,f⟩ := moments
  simp only [score,h.normalized,h.first,h.second,h.joint,← mul_assoc s,h.sign,d,e,f]
  norm_num

theorem constant_win {ι : Type*} (labels : Finset ι) (positive : labels.card ≠ 0)
    (q : Query A) (l r : ι → List A) (b : ι → Bool)
    (hl : ∀ z ∈ labels, q.Good (l z)) (hr : ∀ z ∈ labels, q.Good (r z))
    (s : ℝ) (E : A → ℝ) (h : Input q s E) :
    (∑ z ∈ labels, score s E (q.compress (l z) (r z) (b z))) / labels.card = 17/32 := by
  have equ : ∀ z ∈ labels, score s E (q.compress (l z) (r z) (b z)) = 17/32 :=
    fun z hz => constant_branch q _ _ _ (hl z hz) (hr z hz) s E h
  rw [Finset.sum_congr rfl equ, Finset.sum_const, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr positive)]

#print axioms both_blocks
#print axioms Query.compression
#print axioms constant_win
end Attack
