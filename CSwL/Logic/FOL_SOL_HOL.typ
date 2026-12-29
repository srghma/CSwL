#set page(
  paper: "a4",
  margin: (top: 2.2cm, bottom: 2.2cm, left: 2.2cm, right: 2.2cm),
  numbering: "1",
)
#set text(font: "New Computer Modern", size: 10pt)
#set par(leading: 0.55em, justify: true, first-line-indent: 0pt)

#set heading(numbering: "1")

#show heading.where(level: 1): it => {
  v(0.4em)
  text(size: 14pt, weight: "bold", it)
  v(0.6em)
}

_Color convention: logics whose pure language/axioms are already strong enough to express arithmetic and trigger Gödel's 1st and/or 2nd incompleteness theorems are highlighted in #text(fill: red)[red]. (Pure $bold("FOL")$ is complete; it reaches Gödel's incompleteness only when extended with arithmetic axioms such as $bold("Q")$ or $bold("PA")$.)_

= Minimal Propositional Logic ($bold("MPC")$ / $bold("ML")$)

_Weakest constructive propositional core: single-conclusion sequents ($gamma$ is at most one formula), without *ex falso quodlibet* ($"ff"_L$)._

*Formulas:*
$
  A, B ::= X | "tt" | "ff" | A and B | A or B | A => B wide (not A := A => "ff")
$

*Identity, Cut, and Structural Rules:*
$
  "" / (A tack.r A) quad ("id")
  wide
  (Delta tack.r B quad B, Delta' tack.r gamma) / (Delta, Delta' tack.r gamma) quad ("cut")
$

$
  (Delta tack.r gamma) / (A, Delta tack.r gamma) quad ("weak"_L)
  wide
  (A, A, Delta tack.r gamma) / (A, Delta tack.r gamma) quad ("contr"_L)
  wide
  (Delta tack.r gamma) / ("tt", Delta tack.r gamma) quad ("tt"_L)
  wide
  "" / (tack.r "tt") quad ("tt"_R)
$

*Connective Rules:*
$
  (A_1, Delta tack.r gamma) / (A_1 and A_2, Delta tack.r gamma) quad (and_(L 1))
  wide
  (A_2, Delta tack.r gamma) / (A_1 and A_2, Delta tack.r gamma) quad (and_(L 2))
  wide
  (Delta tack.r B_1 quad Delta tack.r B_2) / (Delta tack.r B_1 and B_2) quad (and_R)
$

$
  (A_1, Delta tack.r gamma quad A_2, Delta tack.r gamma) / (A_1 or A_2, Delta tack.r gamma) quad (or_L)
  wide
  (Delta tack.r B_1) / (Delta tack.r B_1 or B_2) quad (or_(R 1))
  wide
  (Delta tack.r B_2) / (Delta tack.r B_1 or B_2) quad (or_(R 2))
$

$
  (Delta tack.r A quad B, Delta tack.r gamma) / (A => B, Delta tack.r gamma) quad (=>_L)
  wide
  (A, Delta tack.r B) / (Delta tack.r A => B) quad (=>_R)
$

*Fundamental MPC Laws:*
$
              A & => (B => A) wide               &         ("K / weakening") \
  (A => B => C) & => ((A => B) => (A => C)) wide &      ("S / distribution") \
       (A => B) & => (not B => not A) wide       &        ("contraposition") \
              A & => not not A wide              & ("double negation intro") \
  not not not A & <=> not A wide                 &       ("triple negation")
$

---

= Intuitionistic Propositional Logic ($bold("IPC")$ / $bold("IL")$)

_Extends $bold("MPC")$ with *ex falso quodlibet* ($"ff"_L$); corresponds to Intuitionistic Sequent Calculus ($bold("LJ")$)._

*Additional Rule (Principle of Explosion):*
$
  "" / ("ff", Delta tack.r gamma) quad ("ff"_L)
$

*Fundamental IPC Laws (in addition to $bold("MPC")$):*
$
                  "ff" & => A wide                  &         ("ex falso quodlibet") \
          not (A or B) & <=> (not A and not B) wide &                ("De Morgan 1") \
      (not A or not B) & => not (A and B) wide      & ("De Morgan 2, one direction") \
  not not (A or not A) & wide                       &         ("double-negated LEM")
$

---

= Classical Propositional Logic ($bold("CPC")$ / $bold("CL")$)

_Extends $bold("IPC")$ to multi-conclusion sequents ($bold("LK")$), validating the Law of Excluded Middle._

*Classical Structural and Right-Hand Rules:*
$
  (Delta tack.r Gamma) / (Delta tack.r B, Gamma) quad ("weak"_R)
  wide
  (Delta tack.r B, B, Gamma) / (Delta tack.r B, Gamma) quad ("contr"_R)
  wide
  (Delta tack.r Gamma) / (Delta tack.r "ff", Gamma) quad ("ff"_R)
$

*Fundamental CPC Laws (in addition to $bold("IPC")$):*
$
        A or not A & wide                      &      ("Law of Excluded Middle, LEM") \
         not not A & => A wide                 & ("Double Negation Elimination, DNE") \
   ((A => B) => A) & => A wide                 &                     ("Peirce's Law") \
  (not B => not A) & => (A => B) wide          &         ("classical contraposition") \
     not (A and B) & <=> (not A or not B) wide &                      ("De Morgan 2") \
          (A => B) & <=> (not A or B) wide     &             ("material implication")
$

---

= First-Order Logic ($bold("FOL")$)

_Extends Classical Sequent Calculus ($bold("LK")$) with individual terms, equality, and first-order quantifiers._

*Terms and Formulas:*
$
     t & ::= x | f(t_1, dots, t_n) \
  A, B & ::= P(t_1, dots, t_n) | t_1 = t_2 | "tt" | "ff" | A and B | A or B | A => B | forall x. A | exists x. A
$

*First-Order Quantifier Rules:*
$
  (A[x := t], Delta tack.r Gamma) / (forall x. A, Delta tack.r Gamma) quad (forall_L)
  wide
  (Delta tack.r A[x := y], Gamma) / (Delta tack.r forall x. A, Gamma) quad (forall_R, " " y " fresh")
$

$
  (A[x := y], Delta tack.r Gamma) / (exists x. A, Delta tack.r Gamma) quad (exists_L, " " y " fresh")
  wide
  (Delta tack.r A[x := t], Gamma) / (Delta tack.r exists x. A, Gamma) quad (exists_R)
$

_Side condition ("fresh"): $y$ does not occur free in $Delta$, $Gamma$, or in the quantified formula._

*Equality Rules:*
$
  "" / (Delta tack.r t = t, Gamma) quad ("refl")
  wide
  (Delta tack.r t_1 = t_2, Gamma quad Delta tack.r A[x := t_1], Gamma) / (Delta tack.r A[x := t_2], Gamma) quad ("subst")
$

*Fundamental FOL Laws:*
$
              not (forall x. A) & <=> exists x. not A wide                 &  ("quantifier negation " forall) \
              not (exists x. A) & <=> forall x. not A wide                 &  ("quantifier negation " exists) \
            forall x. (A and B) & <=> (forall x. A) and (forall x. B) wide & ("distribution " forall "/" and) \
             exists x. (A or B) & <=> (exists x. A) or (exists x. B) wide  &  ("distribution " exists "/" or) \
  (exists y. forall x. R(x, y)) & => (forall x. exists y. R(x, y)) wide    &             ("quantifier shift") \
                  (forall x. A) & => (exists x. A) wide                    &             ("non-empty domain")
$

---

= #text(fill: red)[Second-Order Logic ($bold("SOL")$)]

_Extends $bold("FOL")$ with predicate variables $X^n, Y^n$ of arity $n$ and second-order quantifiers._

*Formulas:*
$
  A, B ::= dots | X^n (t_1, dots, t_n) | forall X^n. A | exists X^n. A
$

*Second-Order Quantifier Rules:*
$
  (A[X^n := lambda x_1 dots x_n. C], Delta tack.r Gamma) / (forall X^n. A, Delta tack.r Gamma) quad (forall^2_L)
  wide
  (Delta tack.r A[X^n := Y^n], Gamma) / (Delta tack.r forall X^n. A, Gamma) quad (forall^2_R, " " Y^n " fresh")
$

$
  (A[X^n := Y^n], Delta tack.r Gamma) / (exists X^n. A, Delta tack.r Gamma) quad (exists^2_L, " " Y^n " fresh")
  wide
  (Delta tack.r A[X^n := lambda x_1 dots x_n. C], Gamma) / (Delta tack.r exists X^n. A, Gamma) quad (exists^2_R)
$

*Comprehension and Extensionality Laws:*
$
  exists X^n. forall x_1 dots x_n. (X^n (x_1, dots, x_n) <=> C)
  wide & ("Comprehension Axiom, " X^n " not free in " C) \
  t_1 = t_2 <=> forall X^1. (X^1(t_1) <=> X^1(t_2))
  wide & ("Leibniz Equality") \
  (forall x_1 dots x_n. (X^n (x_1, dots, x_n) <=> Y^n (x_1, dots, x_n))) => (X^n = Y^n)
  wide & ("Predicate Extensionality") \
  (forall x. exists y. R(x, y)) => (exists f. forall x. R(x, f(x)))
  wide & ("Second-Order Choice")
$

---

= #text(fill: red)[Higher-Order Logic ($bold("HOL")$ — Simple Type Theory)]

_Generalizes $bold("SOL")$ to all finite simple types; formulas are terms of type $o$._

*Simple Types and Typed Terms:*
$
  alpha, beta &::= iota | o | alpha arrow.r beta \
  M, N &::= x^alpha | c^alpha | (M^(alpha arrow.r beta) N^alpha)^beta | (lambda x^alpha. M^beta)^(alpha arrow.r beta) | (M^alpha = N^alpha)^o | (M^o => N^o)^o | (forall x^alpha. M^o)^o
$

*$lambda$-Conversion Rules:*
$
  "" / (Delta tack.r (lambda x^alpha. M) = (lambda y^alpha. M[x := y]), Gamma) quad (alpha"-conv, " y " fresh")
$

$
  "" / (Delta tack.r ((lambda x^alpha. M) N) = M[x := N], Gamma) quad (beta"-conv")
  wide
  "" / (Delta tack.r (lambda x^alpha. M x) = M, Gamma) quad (eta"-conv, " x " not free in " M)
$

*Higher-Order Quantifier Rules (for any type $alpha$):*
$
  (A[x^alpha := M^alpha], Delta tack.r Gamma) / (forall x^alpha. A, Delta tack.r Gamma) quad (forall^alpha_L)
  wide
  (Delta tack.r A[x^alpha := y^alpha], Gamma) / (Delta tack.r forall x^alpha. A, Gamma) quad (forall^alpha_R, " " y^alpha " fresh")
$

$
  (A[x^alpha := y^alpha], Delta tack.r Gamma) / (exists x^alpha. A, Delta tack.r Gamma) quad (exists^alpha_L, " " y^alpha " fresh")
  wide
  (Delta tack.r A[x^alpha := M^alpha], Gamma) / (Delta tack.r exists x^alpha. A, Gamma) quad (exists^alpha_R)
$

*Extensionality Rules:*
$
  (Delta tack.r forall x^alpha. (M x = N x), Gamma) / (Delta tack.r M = N, Gamma) quad ("funext")
  wide
  (Delta tack.r A <=> B, Gamma) / (Delta tack.r A = B, Gamma) quad ("propext, " A, B : o)
$

*Impredicative Encodings and Higher-Order Laws:*
$
  bot &:= forall P^o. P wide & ("falsity") \
  not A &:= A => bot wide & ("negation") \
  A and B &:= forall P^o. (A => B => P) => P wide & ("conjunction") \
  A or B &:= forall P^o. (A => P) => (B => P) => P wide & ("disjunction") \
  exists x^alpha. A &:= forall P^o. (forall x^alpha. (A => P)) => P wide & ("existential") \
  not exists f^(alpha arrow.r (alpha arrow.r o)). forall S^(alpha arrow.r o). exists x^alpha. (f x = S) wide & ("Cantor's Theorem")
$
