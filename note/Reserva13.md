# Cómo se comprueban las reservas condicionadas

El índice de la celda adicional horizontal de 135 es h. El de la celda adicional vertical de 225 es l. El valor 17 significa que no se condiciona la correspondiente celda. En la marca de 49 se usa el valor 280 para indicar que no se añade el descuento espacial relativo a 49. Estos valores internos reemplazan a −1 en los archivos de texto.

El archivo Reserve13.lean reconstruye los índices de fila, columna y bloque después de las supresiones de 3, 5, 9, 15 y 45. La celda de índice s se obtiene saltando el lugar de 45 en el orden que queda después de borrar 15. Los lugares que se saltan en las seis formas son 6, 7, 0, 1, 8 y 0. Los bloques se ordenan por rama y luego por columna.

Cada celda tiene tres pesos, en milésimas, codificados como dígitos de 10 bits. En los casos con un único tope se coloca su peso en el segundo dígito. La reserva se calcula en unidades de 1/120000. El primer vértice v₀ fija las marcas de 27, 25 y 75. El vértice libre v recorre los 140 valores permitidos. Si (r,c,t) son los índices de la celda, las pérdidas horizontales en sextos y verticales en veinteavos son

$$
x_s=2[r=r_0]+[r=r_v]+2[s=h],
\quad y_s=4[c=c_0]+4[t=t_0]+[c=c_v]+[t=t_v]+4[s=l].
$$

Para cada fila terminal y cada fila de proyección, el predicado Valid exige que cada suma de los tres pesos sea a lo sumo 1000. También exige la identidad

$$
\sum_s(6-x_s)(20-y_s)w_s=\mathrm{penalty}+\mathrm{funds}(v),
$$

donde la reserva en el lado derecho se lee de la palabra original de la tabla. La penalización es 105000, 65000 o 41000 según el número de celdas adicionales observadas. El teorema verified extrae estas condiciones del cálculo con enteros. Las marcas condicionadas y el vector de pesos se eligen antes de cuantificar sobre v.

## Las 868 familias terminales

Los 16 valores posibles de h se dividen en quince casos que no requieren observar l y un caso h = 3. Para h = 3 hay trece valores de l que no requieren distinguir la posición de 49. Los tres restantes requieren recorrer 280 posiciones cada uno. El código de rama conserva el orden de leaves.csv. La función decode recompone la terna de marcas observadas. La función slot escoge una de las 89 filas. Para las ramas con proyección, prSlot realiza la misma tarea para las 18 filas de las dos claves de proyección.

## Control externo de las 1900 filas ordinarias

Las filas ordinarias se revisaron en Python. No se ha completado su verificación en Lean. En ausencia de las dos celdas adicionales, hay una identidad compacta para evaluar los 140 productos de áreas mediante una sola multiplicación por celda. Se emplea la base $B=2^{80}$. Los coeficientes horizontales se colocan en las posiciones $28r$, y los verticales en las posiciones $7c+t$. Al multiplicar, cada exponente de 0 a 139 se alcanza de una sola manera. El coeficiente resultante es el área de la celda en el vértice de ese índice. Al sumar sobre 17 celdas ponderadas, ningún coeficiente excede $17\cdot120\cdot1000$, estrictamente menor que B. El campo de reservas se extrae desplazando la palabra de la tabla 48 bits a la derecha y reteniendo los 32 bits bajos de cada dígito. La equivalencia del cálculo compacto con las áreas individuales se justifica aquí por ausencia de acarreo. El control escalar de Python recorre los 280980 pares de vértice y fila condicionada por separado.

## Reproducción y límites

Ejecutar desde exact/ tras regenerar los archivos de datos.

```sh
python3 reserve13.py --check
python3 check_reserve13.py
```

Las doce filas del primer filtro se agrupan de otra forma y no se incluyen en estos cálculos. El control de reservas presupone las coordenadas normalizadas de cada caso. No deduce esas coordenadas de las cajas iniciales, ni justifica que los costes numéricos dominen todas las cargas reales. La asociación entre una configuración inicial y una de las 1903 claves condicionadas es otra obligación distinta de la selección dentro de la clave final y de las claves de proyección.
