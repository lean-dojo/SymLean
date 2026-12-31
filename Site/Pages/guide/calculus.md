+++
id = "calculus"
kind = "guide"
title = "Calculus"
summary = "Derivatives, gradients, antiderivatives, definite integrals and extrema, each with a theorem about Mathlib’s definitions."
related_guides = ["series-limits", "numerics", "differential-equations", "tactics"]
tutorials = ["first-hour", "proving"]
+++

When a proof needs a derivative or an integral, I don’t want to work it out on paper and then convince Lean of it line by line. Here you can compute derivatives, gradients, antiderivatives, definite integrals and the extrema of polynomials, and use them on their own or as steps in a proof. A derivative comes with a theorem about Mathlib’s `HasDerivAt`, an antiderivative with a theorem about the interval integral, and both carry the conditions they need, such as $x \ne 0$ under a logarithm.

::: commands
### Derivatives
- derive
- grad
### Integrals
- integrate
- nintegrate
- cas-integrate-primitive
### Extrema
- maximize
- minimize
- fit
### Expectations
- expectation
- variance
- covariance
- probability
- quantile
### Markov chains
- stationary
- hittingProbability
- hittingTime
:::

Integration shows the idea best. Finding an antiderivative is a search, and a search can go wrong. Checking one is easy: differentiate it and compare with the integrand. So SymLean prints a candidate only after its derivative matches, and the fundamental theorem of calculus turns that into the theorem. It holds on every interval where the conditions hold, which here means every interval that avoids $x = 0$:

```lean
#cas [integrate x] (1 / (x ^ 3 + x))
```

The search is bounded. It covers polynomials and a table of elementary antiderivatives, substitution, rational functions, integration by parts, polynomials times exponentials, sines and cosines, and rational functions of $\sin x$ and $\cos x$. When no candidate passes the derivative check, the command stops with an error and proves nothing. $e^{x^2}$ is the classic case, since it has no elementary antiderivative, and `nintegrate` gives a definite integral of it as a decimal with a proved error bound instead. When I already have a primitive, from a book or from SymPy, `cas [integrate primitive := F]` checks mine. The extrema modes take a polynomial in one variable, and for other functions on an interval the tactic [[cega]] proves the bounds.

A quadratic function can have several unknowns, parameters and linear constraints. `minimize` then prints a formula for the minimum together with all minimizers. The constraints can be inequalities, so it also solves small linear and quadratic programs exactly, with a case for each region of the parameters:

```lean
#cas [minimize x, x ≥ 0] ((x - a)^2/2 + l*x)
```

Least squares is the case I need most, and `fit` takes it as you would say it, for points, for a function on an interval, or for random variables:

```lean
#cas [fit a b, x in [0, 1]] (exp x ≈ a + b*x)
```

An expectation is an integral too, and for the common laws you don’t have to write the density. `expectation`, `variance` and `covariance` take a function of independent random variables, with laws such as `Normal m v` or `Poisson r`, and give a formula in the parameters. The theorem is about Mathlib’s measure for the law, and about every random variable that has it:

```lean
#cas [variance X ~ Gamma a r] X
```

`probability` answers the other question about such a variable, how likely an event is. Tables stop at three or four standard deviations. Here the digits are proved also far in the tail, up to 10,000 standard deviations, because the kernel evaluates the error function itself:

```lean
#cas [probability X ~ Normal 0 1] X > 10
```

`quantile` goes the other way, from the probability to the number.

When the random variables come one after the other and each one depends on the last, they form a Markov chain. [[stationary]] takes the matrix of the transition probabilities and says where the chain is after a long time, [[hittingProbability]] how likely it is to reach a set of states, and [[hittingTime]] how long that takes. The entries can be parameters. How many tosses of a coin does it take until heads comes twice in a row?

```lean
#cas [hittingTime {2}, 0 < p, p < 1] !![1 - p, p, 0; 1 - p, 0, p; 0, 0, 1]
```

The same statements, written in Mathlib’s notation, are goals that the tactic [[cas]] proves.
