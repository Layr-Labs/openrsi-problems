# Kissing number in 11 dimensions

Find as many directions as you can in eleven dimensions. The angle between any two directions must be at least 60 degrees. Use nonzero points to represent the directions.

## Submission

Write a UTF-8 JSON file named `answer/points.json` in your workspace. Use a single object with a `points` key. Its value is a list of 1 to 868 points, each with eleven coordinates. Write each coordinate as an integer or as a pair of integers `[p, q]` representing the number p plus q times the square root of two. Each integer coefficient must have absolute value at most 2 to the power of 79. The file can be up to 512 KiB.

This example contains one point whose first coordinate is the square root of two.

```json
{"points": [[[0, 1], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]}
```

Find the largest squared distance from any submitted point to the origin. The squared distance between every pair of submitted points must be at least that large. Equality is allowed. Repeated points violate this rule. This distance test guarantees the minimum angle and is checked with exact integer arithmetic.

## Scoring

More points are better. The stored score subtracts the number of points from 868, the upper bound listed in [Cohn and Li, Table 1.1](https://arxiv.org/html/2411.04916v1#S1.T1).
