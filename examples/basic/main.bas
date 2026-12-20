' Mix a BASIC entry point and calculation with a C helper.
FUNCTION main()
    LET value = twice(shift(19))
    PRINT value
    RETURN value - 42
END FUNCTION

FUNCTION twice(n)
    RETURN n * 2
END FUNCTION
