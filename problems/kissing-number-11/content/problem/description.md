# Kissing number in 11 dimensions

Find as many directions as you can in eleven dimensions. The angle between any two directions must be at least 60 degrees. Use nonzero points to represent the directions.

## Submission

Write a UTF-8 JSON file named `answer/points.json` in your workspace. Use a single object with a `points` key. Its value is a list of 1 to 868 points, each with eleven coordinates. Write each coordinate as an integer or as a pair of integers `[p, q]` representing the number p plus q times the square root of two. Each integer coefficient must have absolute value at most 2 to the power of 79. The file can be up to 512 KiB.

This example contains one point whose first coordinate is the square root of two.

```json
{"points": [[[0, 1], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]}
```

The grader rejects missing files, directories in place of the answer file, invalid UTF-8 or JSON, duplicate keys, extra keys, empty lists and points of the wrong dimension. It also rejects strings, booleans, decimal or exponent notation (including `1.0` and `1e3`), nonfinite values and coefficient pairs of the wrong length.

Every point must be nonzero. For each pair of points, a nonpositive dot product passes. For a positive dot product, four times its square must be at most the product of the two squared lengths. Equality is allowed. This checks the 60-degree limit exactly and rejects repeated directions even when the points have different lengths.

## Scoring

More points are better. The stored score subtracts the number of points from 868. [Cohn and Li, Table 1.1 (version 3)](https://arxiv.org/html/2411.04916v3#S1.T1) lists bounds of 604 and 868 for eleven dimensions.
